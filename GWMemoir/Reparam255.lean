import GWMemoir.Reparam255Deriv

/-!
# Theorem 2.55: reparametrization by a smooth family of diffeomorphisms is sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.55, p. 56.

**Statement in the memoir.**  Let `D` be the closed unit disc, `V ⊂ ℝ^N` open, and `v ↦ φ_v` a
smooth family of diffeomorphisms of `D` with compact support in the interior of `D`.  With
`E_m = H^{3+m}(D, ℝⁿ)`, the map `Φ : V ⊕ E → E`, `Φ(v, u) = u ∘ φ_v`, is sc-smooth.

**The setting of the formalization.**
* The disc is replaced by the cylinder `ℝ × S¹` (functions on `ℝ²`, `1`-periodic in `t`), and the
  interior of `D` by the open strip `ℝ × (0, 1)`.  Since `φ_v - id` has compact support in the
  open set, only a compact piece of the domain matters, and the scale is that of the formalization,
  `E_m = H^{ℓ + m, δ_m}(ℝ × S¹)` (`Zs δ h0 hmono ℓ`), for any `ℓ` (the memoir has `ℓ = 3`) and any
  strictly increasing weights `δ_m ≥ 0`; the weights play no role because `φ_v = id` outside a
  compact set.
* The functions are real-valued; for `ℝⁿ`-valued maps `Φ` acts componentwise.
* The parameter space is any finite-dimensional real normed space `W` (for instance `ℝ^N`).
* The hypotheses (`rp255_ReparamFamily`): `(v, x) ↦ φ(v, x)` is jointly smooth; for `v ∈ V`,
  `φ_v = φ(v, ·)` is a diffeomorphism of `ℝ²` (a smooth two-sided inverse), and `φ_v = id`
  outside a compact `K₀ ⊂ ℝ × (0, 1)` that does not depend on `v`.  The memoir asks for compact
  support of each `φ_v`; the uniform `K₀` is how we read "compact support" for a family (it holds
  locally in `v` for a family with compact support in `(v, x)`).  Remark 2.56 notes that the `φ_v`
  must be smooth embeddings; here they are diffeomorphisms.

**Proof.**  Choose a cutoff `a` with `a = 1` on `K₀` and support in a compact `K ⊂ ℝ × (0, 1)`.
Then `u ∘ φ_v = u - a u + a · (u ∘ φ_v)`.  The family `v ↦ a · (· ∘ φ_v)` lies in the class
`IsScFam n` for every `n` (`rp255_isScFam`): continuity (`rp255_famC`), and its derivative is a
sum of three families of the same form applied to `u`, `∂_s u`, `∂_t u` (`rp255_famD`), which
allows an induction on `n` with the parameter space doubling at each step.  `IsScFam.isSck` turns
this into sc^n of `(v, u) ↦ T(v) u`.

## Main results

* **`memoir_theorem_2_55`**: `Φ` is sc-smooth on `V ⊕ E` and `Φ(v, u) = u ∘ φ_v` a.e., on every
  level.
* `rp255_rotFamily`: a witness — rotations about `(0, 1/2)` by the angle `v χ(|x - (0, 1/2)|²)`,
  `χ` a cutoff; `φ_π` is not the identity (`rp255_rot_ne_id`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg FamC FamD IsScFam Zs famMap famDom isScFam_const)

noncomputable section

namespace GWMemoir.Reparam255

open GWMemoir.ChartChange

/-! ## 1. All orders -/

section Induction

variable {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openStrip)
variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The family `p ↦ b_p · (· ∘ ψ_p)` is in the class `IsScFam n` for every `n`.** -/
theorem rp255_isScFam (n : ℕ) : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {B : Set P} {b : P × (ℝ × ℝ) → ℝ} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ},
    rp255_Hyp K B b Ψ →
      IsScFam n P (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) B (rp255_core hK hKs ℓ δ h0 hmono b Ψ) := by
  induction n with
  | zero => intro P _ _ _ B b Ψ h; exact rp255_famC hK hKs ℓ δ h0 hmono h
  | succ n ih =>
    intro P _ _ _ B b Ψ h
    exact ⟨rp255_famC hK hKs ℓ δ h0 hmono h, rp255_T' hK hKs ℓ δ h0 hmono b Ψ,
      rp255_famD hK hKs ℓ δ h0 hmono h,
      rp255_isScFam_T' hK hKs ℓ δ h0 hmono (ih h.d1) (ih h.d2) (ih h.d3)⟩

end Induction

/-! ## 2. The hypotheses on the family of diffeomorphisms -/

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **A smooth family of diffeomorphisms with compact support in the open strip**, parametrized
by the open set `V ⊆ W`. -/
structure rp255_ReparamFamily (V : Set W) (φ : W × (ℝ × ℝ) → ℝ × ℝ) : Prop where
  isOpen : IsOpen V
  smooth : ContDiff ℝ ∞ φ
  diffeo : ∀ v ∈ V, ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ g ∧
    Function.LeftInverse g (fun x => φ (v, x)) ∧ Function.RightInverse g (fun x => φ (v, x))
  supp : ∃ K₀ : Set (ℝ × ℝ), IsCompact K₀ ∧ K₀ ⊆ openStrip ∧ ∀ v ∈ V, ∀ x ∉ K₀, φ (v, x) = x

/-- A cutoff `a = 1` on `K₀` with support in a compact subset of the open strip. -/
lemma rp255_exists_cutoff {K₀ : Set (ℝ × ℝ)} (hK₀ : IsCompact K₀) (hK₀s : K₀ ⊆ openStrip) :
    ∃ K : Set (ℝ × ℝ), ∃ a : ℝ × ℝ → ℝ, IsCompact K ∧ K ⊆ openStrip ∧ K₀ ⊆ K ∧
      ContDiff ℝ ∞ a ∧ tsupport a ⊆ K ∧ ∀ x ∈ K₀, a x = 1 := by
  obtain ⟨ε, hε, hεs⟩ := hK₀.exists_cthickening_subset_open isOpen_openStrip hK₀s
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ × ℝ)
    (n := ⊤) hK₀.isClosed (t := Metric.thickening ε K₀)
    (by rw [Metric.isOpen_thickening.interior_eq]; exact Metric.self_subset_thickening hε K₀)
  refine ⟨Metric.cthickening ε K₀, f, hK₀.cthickening, hεs, Metric.self_subset_cthickening K₀,
    ?_, ?_, fun x hx => hf1.self_of_nhdsSet x hx⟩
  · exact contMDiff_iff_contDiff.1 f.contMDiff
  · refine closure_minimal (fun x hx => ?_) Metric.isClosed_cthickening
    by_contra h
    exact hx (hf0 x fun h' => h (Metric.thickening_subset_cthickening ε K₀ h'))

/-- `φ_v` maps `K₀` into `K₀`. -/
lemma rp255_mapsTo_K₀ {V : Set W} {φ : W × (ℝ × ℝ) → ℝ × ℝ} {K₀ : Set (ℝ × ℝ)}
    (hinj : ∀ v ∈ V, Function.Injective fun x => φ (v, x))
    (hK₀ : ∀ v ∈ V, ∀ x ∉ K₀, φ (v, x) = x) {v : W} (hv : v ∈ V) {x : ℝ × ℝ} (hx : x ∈ K₀) :
    φ (v, x) ∈ K₀ := by
  by_contra h
  have := hK₀ v hv _ h
  exact h (by rw [hinj v hv this]; exact hx)

/-- The determinant of the derivative of a map with a smooth left inverse does not vanish. -/
lemma rp255_det_ne_zero {f g : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgf : Function.LeftInverse g f) (x : ℝ × ℝ) : (fderiv ℝ f x).det ≠ 0 := by
  have hc : fderiv ℝ (g ∘ f) x = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) :=
    fderiv_comp x ((hg.differentiable (by simp)) _) ((hf.differentiable (by simp)) _)
  have hid : g ∘ f = id := funext hgf
  rw [hid, fderiv_id] at hc
  intro h0
  have h1 : (ContinuousLinearMap.id ℝ (ℝ × ℝ)).det = 1 := by
    simp [ContinuousLinearMap.det]
  rw [hc] at h1
  have : ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)).det =
      (fderiv ℝ g (f x)).det * (fderiv ℝ f x).det := by
    simp only [ContinuousLinearMap.det]
    exact LinearMap.det_comp _ _
  rw [this, h0, mul_zero] at h1
  exact zero_ne_one h1

/-! ## 3. The map `Φ` -/

section Phi

variable {V : Set W} {φ : W × (ℝ × ℝ) → ℝ × ℝ}
variable {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openStrip)
variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The family `T(v) = 1 - a · (·) + a · (· ∘ φ_v)`** of sc-operators `E → E`. -/
def rp255_TΦ (a : ℝ × ℝ → ℝ) (φ : W × (ℝ × ℝ) → ℝ × ℝ) (v : W) :
    ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  (ScOperator.id _ + rp255_opSc hK hKs ℓ δ h0 hmono (fun x => -a x) id) +
    rp255_core hK hKs ℓ δ h0 hmono (fun z => a z.2) φ v

/-- The value of `b · (u ∘ ψ)`. -/
lemma rp255_coeFn_opH {b : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} (h : rp255_Ok (K := K) b ψ)
    {k : ℕ} {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (u : H k hd) :
    (valCLM k hd' (rp255_opH hK hKs b ψ k hd hd' u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => b x * valCLM k hd u (ψ x) := by
  rw [rp255_opH_of hK hKs h]
  exact ChartChange.coeFn_op (D := rp255_cc hK hKs h.2) h.1.1 h.1.2 hd' u

include hKs in
lemma rp255_cond_id : rp255_Cond K (id : ℝ × ℝ → ℝ × ℝ) := by
  refine ⟨contDiff_id, injOn_id K, fun x _ => ?_, fun x hx => hKs hx⟩
  rw [fderiv_id]
  simp [ContinuousLinearMap.det]

include hKs in
/-- The conditions on `φ_v` on the support `K` of the cutoff. -/
lemma rp255_cond_φ (hF : rp255_ReparamFamily V φ) {K₀ : Set (ℝ × ℝ)} (hK₀s : K₀ ⊆ openStrip)
    (hK₀ : ∀ v ∈ V, ∀ x ∉ K₀, φ (v, x) = x) {v : W} (hv : v ∈ V) :
    rp255_Cond K fun x => φ (v, x) := by
  obtain ⟨g, hg, hgl, -⟩ := hF.diffeo v hv
  have hinj : ∀ v ∈ V, Function.Injective fun x => φ (v, x) := fun v hv => by
    obtain ⟨g, -, hgl, -⟩ := hF.diffeo v hv
    exact hgl.injective
  refine ⟨rp255_contDiff_slice hF.smooth v, (hinj v hv).injOn, fun x _ =>
    rp255_det_ne_zero (rp255_contDiff_slice hF.smooth v) hg hgl x, fun x hx => ?_⟩
  by_cases hx0 : x ∈ K₀
  · exact hK₀s (rp255_mapsTo_K₀ hinj hK₀ hv hx0)
  · show φ (v, x) ∈ openStrip
    rw [hK₀ v hv x hx0]; exact hKs hx

variable [FiniteDimensional ℝ W]

/-- `v ↦ T(v)` is in the class `IsScFam n` for every `n`. -/
theorem rp255_isScFam_TΦ (hF : rp255_ReparamFamily V φ) {K₀ : Set (ℝ × ℝ)}
    (hK₀s : K₀ ⊆ openStrip) (hK₀ : ∀ v ∈ V, ∀ x ∉ K₀, φ (v, x) = x) {a : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (haK : tsupport a ⊆ K) (n : ℕ) :
    IsScFam n W (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) V (rp255_TΦ hK hKs ℓ δ h0 hmono a φ) := by
  have hyp : rp255_Hyp K V (fun z : W × (ℝ × ℝ) => a z.2) φ :=
    { isOpen := hF.isOpen
      smooth_b := ha.comp contDiff_snd
      supp_b := fun z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (haK h))
      smooth_Ψ := hF.smooth
      cond := fun v hv => rp255_cond_φ hKs hF hK₀s hK₀ hv }
  exact (isScFam_const n V _).add (rp255_isScFam hK hKs ℓ δ h0 hmono n hyp)

/-- **On every level, `T(v) u = u ∘ φ_v`** (almost everywhere). -/
theorem rp255_coeFn_TΦ (hF : rp255_ReparamFamily V φ) {K₀ : Set (ℝ × ℝ)}
    (hK₀s : K₀ ⊆ openStrip) (hK₀ : ∀ v ∈ V, ∀ x ∉ K₀, φ (v, x) = x) {a : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (haK : tsupport a ⊆ K) (ha1 : ∀ x ∈ K₀, a x = 1) {v : W} (hv : v ∈ V)
    (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    (valCLM _ _ (rp255_TΦ hK hKs ℓ δ h0 hmono a φ v m u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => valCLM _ _ u (φ (v, x)) := by
  have hok1 : rp255_Ok (K := K) (fun x => -a x) id :=
    ⟨⟨ha.neg, by show tsupport (-a) ⊆ K; rw [tsupport_neg]; exact haK⟩, rp255_cond_id hKs⟩
  have hok2 : rp255_Ok (K := K) (fun x => a x) (fun x => φ (v, x)) :=
    ⟨⟨ha, haK⟩, rp255_cond_φ hKs hF hK₀s hK₀ hv⟩
  have e1 := rp255_coeFn_opH hK hKs hok1 (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m) u
  have e2 := rp255_coeFn_opH hK hKs hok2 (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m) u
  set X1 := rp255_opH hK hKs (fun x => -a x) id (ℓ + m) (δ_nonneg δ h0 hmono m)
    (δ_nonneg δ h0 hmono m) u
  set X2 := rp255_opH hK hKs (fun x => a x) (fun x => φ (v, x)) (ℓ + m) (δ_nonneg δ h0 hmono m)
    (δ_nonneg δ h0 hmono m) u
  show (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (u + X1 + X2) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  rw [map_add, map_add]
  filter_upwards [Lp.coeFn_add (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u +
      valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) X1) (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) X2),
    Lp.coeFn_add (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u)
      (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) X1), e1, e2]
    with x c1 c2 c3 c4
  rw [c1, Pi.add_apply, c2, Pi.add_apply, c3, c4]
  change valCLM _ _ u x + -a x * valCLM _ _ u x + a x * valCLM _ _ u (φ (v, x)) = _
  by_cases hx : x ∈ K₀
  · rw [ha1 x hx]; ring
  · rw [hK₀ v hv x hx]; ring

end Phi

/-! ## 4. Theorem 2.55 -/

section Main

variable [FiniteDimensional ℝ W] {V : Set W} {φ : W × (ℝ × ℝ) → ℝ × ℝ}

open Classical in
/-- **The map `Φ(v, u) = u ∘ φ_v`** on `V ⊕ E`, `E_m = H^{ℓ+m, δ_m}(ℝ × S¹)` (`0` if the
hypotheses do not hold). -/
def rp255_Φ (φ : W × (ℝ × ℝ) → ℝ × ℝ) (V : Set W) (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ((ScBanach.const W).prod (Zs δ h0 hmono ℓ)) 0 → (Zs δ h0 hmono ℓ) 0 :=
  if hF : rp255_ReparamFamily V φ then
    famMap (rp255_TΦ (rp255_exists_cutoff hF.supp.choose_spec.1
        hF.supp.choose_spec.2.1).choose_spec.choose_spec.1
      (rp255_exists_cutoff hF.supp.choose_spec.1
        hF.supp.choose_spec.2.1).choose_spec.choose_spec.2.1 ℓ δ h0 hmono
      (rp255_exists_cutoff hF.supp.choose_spec.1 hF.supp.choose_spec.2.1).choose_spec.choose φ)
  else fun _ => 0

/-- **Theorem 2.55** (HWZ, *Applications of Polyfold Theory I*, p. 56), in the setting of the
formalization (see the module docstring): for a smooth family `φ` of diffeomorphisms of the
cylinder with uniform compact support in the open strip, parametrized by an open `V` in a
finite-dimensional space, the map `Φ : V ⊕ E → E`, `Φ(v, u) = u ∘ φ_v`, is sc-smooth, where
`E_m = H^{ℓ+m, δ_m}(ℝ × S¹)`.  The second part says that `Φ(v, u)` is `u ∘ φ_v` almost
everywhere. -/
theorem memoir_theorem_2_55 (hF : rp255_ReparamFamily V φ) (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    IsScSmooth (famDom (Zs δ h0 hmono ℓ) V) (rp255_Φ φ V ℓ δ h0 hmono) ∧
      ∀ v ∈ V, ∀ u : (Zs δ h0 hmono ℓ) 0,
        (valCLM _ _ (rp255_Φ φ V ℓ δ h0 hmono (v, u)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
          fun x => valCLM _ _ u (φ (v, x)) := by
  have hc := rp255_exists_cutoff hF.supp.choose_spec.1 hF.supp.choose_spec.2.1
  obtain ⟨hK, hKs, -, ha, haK, ha1⟩ := hc.choose_spec.choose_spec
  have hK₀s := hF.supp.choose_spec.2.1
  have hK₀ := hF.supp.choose_spec.2.2
  have e : rp255_Φ φ V ℓ δ h0 hmono = famMap (rp255_TΦ hK hKs ℓ δ h0 hmono hc.choose_spec.choose φ) := by
    rw [rp255_Φ, dif_pos hF]
  rw [e]
  refine ⟨fun n => (rp255_isScFam_TΦ hK hKs ℓ δ h0 hmono hF hK₀s hK₀ ha haK n).isSck hF.isOpen,
    fun v hv u => ?_⟩
  exact rp255_coeFn_TΦ hK hKs ℓ δ h0 hmono hF hK₀s hK₀ ha haK ha1 hv 0 u

end Main

/-! ## 5. A witness: rotations cut off near the boundary -/

/-- The cutoff `χ(y) = 1` for `y ≤ 1/32`, `0` for `y ≥ 1/16`. -/
def rp255_χ (y : ℝ) : ℝ := Real.smoothTransition (2 - 32 * y)

/-- Rotation about `(0, 1/2)` by the angle `v χ(|x - (0, 1/2)|²)`. -/
def rp255_rot (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (Real.cos (z.1 * rp255_χ (z.2.1 ^ 2 + (z.2.2 - 1 / 2) ^ 2)) * z.2.1 -
      Real.sin (z.1 * rp255_χ (z.2.1 ^ 2 + (z.2.2 - 1 / 2) ^ 2)) * (z.2.2 - 1 / 2),
    1 / 2 + (Real.sin (z.1 * rp255_χ (z.2.1 ^ 2 + (z.2.2 - 1 / 2) ^ 2)) * z.2.1 +
      Real.cos (z.1 * rp255_χ (z.2.1 ^ 2 + (z.2.2 - 1 / 2) ^ 2)) * (z.2.2 - 1 / 2)))

lemma rp255_contDiff_χ : ContDiff ℝ ∞ rp255_χ :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

lemma rp255_contDiff_rot : ContDiff ℝ ∞ rp255_rot := by
  have hθ : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) =>
      z.1 * rp255_χ (z.2.1 ^ 2 + (z.2.2 - 1 / 2) ^ 2) :=
    contDiff_fst.mul (rp255_contDiff_χ.comp
      (((contDiff_fst.comp contDiff_snd).pow 2).add
        (((contDiff_snd.comp contDiff_snd).sub contDiff_const).pow 2)))
  have h1 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => z.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => z.2.2 - 1 / 2 :=
    (contDiff_snd.comp contDiff_snd).sub contDiff_const
  exact (((Real.contDiff_cos.comp hθ).mul h1).sub ((Real.contDiff_sin.comp hθ).mul h2)).prodMk
    (contDiff_const.add (((Real.contDiff_sin.comp hθ).mul h1).add
      ((Real.contDiff_cos.comp hθ).mul h2)))

/-- `φ_{-v} ∘ φ_v = id`. -/
lemma rp255_rot_inv (v : ℝ) (x : ℝ × ℝ) : rp255_rot (-v, rp255_rot (v, x)) = x := by
  obtain ⟨s, t⟩ := x
  set θ := v * rp255_χ (s ^ 2 + (t - 1 / 2) ^ 2) with hθ
  have hr : (Real.cos θ * s - Real.sin θ * (t - 1 / 2)) ^ 2 +
      (1 / 2 + (Real.sin θ * s + Real.cos θ * (t - 1 / 2)) - 1 / 2) ^ 2 =
      s ^ 2 + (t - 1 / 2) ^ 2 := by
    linear_combination (s ^ 2 + (t - 1 / 2) ^ 2) * Real.sin_sq_add_cos_sq θ
  have hc := Real.sin_sq_add_cos_sq θ
  simp only [rp255_rot]
  rw [← hθ, hr, neg_mul, ← hθ, Real.cos_neg, Real.sin_neg]
  refine Prod.ext ?_ ?_
  · simp only
    linear_combination s * hc
  · simp only
    linear_combination (t - 1 / 2) * hc

lemma rp255_χ_eq_zero {y : ℝ} (hy : 1 / 16 ≤ y) : rp255_χ y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The compact set `K₀ = [-1/4, 1/4] × [1/4, 3/4]`. -/
def rp255_K₀ : Set (ℝ × ℝ) := Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (1 / 4 : ℝ) (3 / 4)

lemma rp255_rot_eq_of_notMem (v : ℝ) {x : ℝ × ℝ} (hx : x ∉ rp255_K₀) : rp255_rot (v, x) = x := by
  obtain ⟨s, t⟩ := x
  have hy : 1 / 16 ≤ s ^ 2 + (t - 1 / 2) ^ 2 := by
    simp only [rp255_K₀, mem_prod, mem_Icc, not_and_or, not_le] at hx
    rcases hx with (h | h) | (h | h) <;> nlinarith [sq_nonneg s, sq_nonneg (t - 1 / 2)]
  simp only [rp255_rot]
  rw [rp255_χ_eq_zero hy, mul_zero, Real.cos_zero, Real.sin_zero]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- **The witness**: the cut-off rotations satisfy the hypotheses of Theorem 2.55 with
`V = ℝ`. -/
theorem rp255_rotFamily : rp255_ReparamFamily (univ : Set ℝ) rp255_rot where
  isOpen := isOpen_univ
  smooth := rp255_contDiff_rot
  diffeo v _ := ⟨fun x => rp255_rot (-v, x),
    rp255_contDiff_rot.comp (contDiff_const.prodMk contDiff_id),
    fun x => rp255_rot_inv v x,
    fun x => by simpa using rp255_rot_inv (-v) x⟩
  supp := ⟨rp255_K₀, isCompact_Icc.prod isCompact_Icc, fun x hx => ⟨mem_univ _, by
      simp only [rp255_K₀, mem_prod, mem_Icc] at hx
      exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩,
    fun v _ x hx => rp255_rot_eq_of_notMem v hx⟩

/-- The family is not trivial: `φ_π` moves `(1/8, 1/2)` to `(-1/8, 1/2)`. -/
theorem rp255_rot_ne_id : rp255_rot (Real.pi, ((1 / 8 : ℝ), (1 / 2 : ℝ))) ≠ ((1 / 8 : ℝ), (1 / 2 : ℝ)) := by
  have hχ : rp255_χ ((1 / 8 : ℝ) ^ 2 + ((1 / 2 : ℝ) - 1 / 2) ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  simp only [rp255_rot, hχ, mul_one, Real.cos_pi, Real.sin_pi]
  intro h
  have := congrArg Prod.fst h
  norm_num at this

/-- The weights `δ_m = m` are admissible, so the scale exists. -/
example : IsScSmooth (famDom (Zs (fun m : ℕ => (m : ℝ)) (Nat.cast_nonneg 0)
    Nat.strictMono_cast 3) (univ : Set ℝ))
    (rp255_Φ rp255_rot univ 3 (fun m : ℕ => (m : ℝ)) (Nat.cast_nonneg 0) Nat.strictMono_cast) :=
  (memoir_theorem_2_55 rp255_rotFamily 3 _ _ _).1

end GWMemoir.Reparam255
