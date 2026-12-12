import GWMemoir.P1NCR
import GWMemoir.P1SmCROnto

/-!
# Transversality at the solutions of a ghost-bubble chart of `Z_{0,3}(ℙ¹)` over `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
Theorem 4.6 (p. 101), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, in the
chart `(a, η) ↦ (S_a, M_c ∘ ⊕_a exp_{u₀}(η))` of a stratum `D_{ij}`, `(a, η) ∈ ℂ ⊕ E_{u₀}`,
`E_{u₀} = {η ∈ H^{3,δ₀}_c(u₀*TS²) | η(σ) = 0}` (`GWMemoir.P1NodeSplice`).

At the centre `(0, 0)` the linearization of the section in the direction of `η` is the
Cauchy–Riemann operator of `u₀*TS²`: `TS² = O(2)` on the main sphere and the trivial bundle
`T_{e₂}S²` on the ghost sphere.  Its kernel consists of the holomorphic fields along `u₀`:

  `P1NCHol η`: `η` is a holomorphic vector field on the main sphere and constant on the ghost
  sphere.

## The count

A holomorphic vector field of `S²` is determined by its values at three points
(`p1nc_vf_eq_zero`).  The sections of `E_{u₀}` vanish at `σ = e₁` and have matching values at
the node, so on the space

  `p1ncK = {x ∈ E_{u₀} | P1NCHol η_x}`

the evaluation `x ↦ (η_x(e₀), η_x(node))` is injective (**`p1ncKEv_injective`**) and
`dim p1ncK ≤ 4` (**`p1ncK_finrank_le`**): `6 − 2` for `O(2)(−σ)` on the main sphere, and the
constant of the ghost sphere is determined by the matching condition.

## Transversality from the index

For a linear map `S` on `ℂ × V` and a subspace `K ⊆ V` with `dim K ≤ 4` which contains every `v`
with `S(0, v) = 0`: `dim ker S ≤ 2 + 4`, so if `S` has index `6` then `S` is onto,
`dim ker S = 6`, `dim K = 4`, `S(0, v) = 0` for all `v ∈ K`, and every `a ∈ ℂ` is the first
component of an element of the kernel (**`p1nc_onto_of_index`**).  For the chart:

* **`p1nc_transversal`**: an sc-Fredholm operator `T` of index `6` on `ℂ ⊕ E_{u₀}` whose
  elements `(0, v)` of the kernel are holomorphic fields along `u₀` (`P1NCKerHol`) is onto, with
  kernel of dimension `6 = 2 + 4`: the gluing parameter `a` and the tangent space `p1ncK` of the
  solutions over `a = 0` (the centres of the stratum with the value at `σ` prescribed,
  `GWMemoir.p1nc_zero_eq_centre`).

The linearization of the filled section at `(0, 0)` is to be supplied as such a `T`; its
Fredholm property with index `6` is the count
`2 + (6 − 2) + 2 − 2 = a + O(2)(−σ) + ghost − matching`.

* `p1nc_onto_of_index_witness`: the hypotheses of the linear statement can be met;
* `p1ncK_finrank_le_witness`: the hypotheses of the chart (an atlas, weights, density) can be
  met.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Linear algebra -/

section Lin

variable {V F : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup F] [Module ℝ F]

/-- The elements `(0, v)` of the kernel of `S`, as a subspace of the kernel, inject into a
subspace `K` which contains them. -/
theorem p1nc_finrank_ker_le (S : (ℂ × V) →ₗ[ℝ] F) (K : Submodule ℝ V) [FiniteDimensional ℝ K]
    [FiniteDimensional ℝ (LinearMap.ker S)] (hker : ∀ v : V, S ((0 : ℂ), v) = 0 → v ∈ K) :
    finrank ℝ (LinearMap.ker S) ≤ 2 + finrank ℝ K ∧
      finrank ℝ (LinearMap.ker S) =
        finrank ℝ (LinearMap.range ((LinearMap.fst ℝ ℂ V).comp (LinearMap.ker S).subtype)) +
        finrank ℝ (LinearMap.ker ((LinearMap.fst ℝ ℂ V).comp (LinearMap.ker S).subtype)) ∧
      finrank ℝ (LinearMap.ker ((LinearMap.fst ℝ ℂ V).comp (LinearMap.ker S).subtype)) ≤
        finrank ℝ K := by
  set π : LinearMap.ker S →ₗ[ℝ] ℂ := (LinearMap.fst ℝ ℂ V).comp (LinearMap.ker S).subtype
    with hπ
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  have hr : finrank ℝ (LinearMap.range π) ≤ 2 := by
    have := Submodule.finrank_le (LinearMap.range π)
    rwa [Complex.finrank_real_complex] at this
  have hmem : ∀ x : LinearMap.ker π, (x.1.1.2 : V) ∈ K := fun x => by
    refine hker _ ?_
    have h1 : (x.1.1.1 : ℂ) = 0 := x.2
    have h2 : S x.1.1 = 0 := x.1.2
    have e : ((0 : ℂ), x.1.1.2) = x.1.1 := Prod.ext h1.symm rfl
    rw [e]; exact h2
  let g : LinearMap.ker π →ₗ[ℝ] K :=
    { toFun := fun x => ⟨x.1.1.2, hmem x⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hg : Injective g := fun x y hxy => by
    have h2 : (x.1.1.2 : V) = y.1.1.2 := congrArg Subtype.val hxy
    have hx1 : (x.1.1.1 : ℂ) = 0 := x.2
    have hy1 : (y.1.1.1 : ℂ) = 0 := y.2
    exact Subtype.ext (Subtype.ext (Prod.ext (hx1.trans hy1.symm) h2))
  have hk := LinearMap.finrank_le_finrank_of_injective hg
  exact ⟨by omega, hrn.symm, hk⟩

/-- **Transversality from the index**: let `S` be a linear map on `ℂ × V` with finite-dimensional
kernel and cokernel and index `6`, and `K ⊆ V` a subspace of dimension `≤ 4` containing every `v`
with `S(0, v) = 0`.  Then `S` is onto, `dim ker S = 6`, `dim K = 4`, `S(0, v) = 0` for every
`v ∈ K`, and every `a ∈ ℂ` is the first component of an element of the kernel. -/
theorem p1nc_onto_of_index (S : (ℂ × V) →ₗ[ℝ] F) (K : Submodule ℝ V) [FiniteDimensional ℝ K]
    (hS : HasFiniteIndex S) (hidx : linIndex S = 6) (hK : finrank ℝ K ≤ 4)
    (hker : ∀ v : V, S ((0 : ℂ), v) = 0 → v ∈ K) :
    Surjective S ∧ finrank ℝ (LinearMap.ker S) = 6 ∧ finrank ℝ K = 4 ∧
      (∀ v ∈ K, S ((0 : ℂ), v) = 0) ∧ ∀ a : ℂ, ∃ v : V, S (a, v) = 0 := by
  have := hS.finite_ker
  have := hS.finite_coker
  set π : LinearMap.ker S →ₗ[ℝ] ℂ := (LinearMap.fst ℝ ℂ V).comp (LinearMap.ker S).subtype
    with hπ
  obtain ⟨hle, hsum, hkK⟩ := p1nc_finrank_ker_le S K hker
  change finrank ℝ (LinearMap.ker S) =
    finrank ℝ (LinearMap.range π) + finrank ℝ (LinearMap.ker π) at hsum
  change finrank ℝ (LinearMap.ker π) ≤ finrank ℝ K at hkK
  have hr : finrank ℝ (LinearMap.range π) ≤ 2 := by
    have := Submodule.finrank_le (LinearMap.range π)
    rwa [Complex.finrank_real_complex] at this
  unfold linIndex at hidx
  have hk6 : finrank ℝ (LinearMap.ker S) = 6 := by omega
  have hc : finrank ℝ (F ⧸ LinearMap.range S) = 0 := by omega
  have hK4 : finrank ℝ K = 4 := by omega
  have hr2 : finrank ℝ (LinearMap.range π) = 2 := by omega
  have hkπ : finrank ℝ (LinearMap.ker π) = 4 := by omega
  have hsurj : Surjective S := by
    have hs := Module.finrank_zero_iff.1 hc
    rw [Submodule.Quotient.subsingleton_iff] at hs
    exact LinearMap.range_eq_top.1 hs
  have hπtop : LinearMap.range π = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hr2, Complex.finrank_real_complex])
  -- the injection of `ker π` into `K` is onto
  have hmem : ∀ x : LinearMap.ker π, (x.1.1.2 : V) ∈ K := fun x => by
    refine hker _ ?_
    have h1 : (x.1.1.1 : ℂ) = 0 := x.2
    have h2 : S x.1.1 = 0 := x.1.2
    have e : ((0 : ℂ), x.1.1.2) = x.1.1 := Prod.ext h1.symm rfl
    rw [e]; exact h2
  let g : LinearMap.ker π →ₗ[ℝ] K :=
    { toFun := fun x => ⟨x.1.1.2, hmem x⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hg : Injective g := fun x y hxy => by
    have h2 : (x.1.1.2 : V) = y.1.1.2 := congrArg Subtype.val hxy
    have hx1 : (x.1.1.1 : ℂ) = 0 := x.2
    have hy1 : (y.1.1.1 : ℂ) = 0 := y.2
    exact Subtype.ext (Subtype.ext (Prod.ext (hx1.trans hy1.symm) h2))
  have hgs : Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hkπ.trans hK4.symm)).1 hg
  refine ⟨hsurj, hk6, hK4, fun v hv => ?_, fun a => ?_⟩
  · obtain ⟨x, hx⟩ := hgs ⟨v, hv⟩
    have h1 : (x.1.1.1 : ℂ) = 0 := x.2
    have h2 : S x.1.1 = 0 := x.1.2
    have h3 : (x.1.1.2 : V) = v := congrArg Subtype.val hx
    have e : ((0 : ℂ), v) = x.1.1 := Prod.ext h1.symm h3.symm
    rw [e]; exact h2
  · have ha : a ∈ LinearMap.range π := by rw [hπtop]; trivial
    obtain ⟨x, hx⟩ := ha
    have h1 : (x.1.1 : ℂ) = a := hx
    have h2 : S x.1 = 0 := x.2
    exact ⟨x.1.2, by rw [show (a, x.1.2) = x.1 from Prod.ext h1.symm rfl]; exact h2⟩

/-- **The hypotheses of `p1nc_onto_of_index` can be met**: `V = K = ℝ⁴`, `F = 0`, `S = 0`. -/
theorem p1nc_onto_of_index_witness :
    ∃ (S : (ℂ × (Fin 4 → ℝ)) →ₗ[ℝ] PUnit.{1}) (K : Submodule ℝ (Fin 4 → ℝ)),
      HasFiniteIndex S ∧ linIndex S = 6 ∧ finrank ℝ K ≤ 4 ∧
        ∀ v : Fin 4 → ℝ, S ((0 : ℂ), v) = 0 → v ∈ K := by
  refine ⟨0, ⊤, ⟨inferInstance, inferInstance⟩, ?_, ?_, fun _ _ => trivial⟩
  · unfold linIndex
    rw [LinearMap.ker_zero, finrank_top, finrank_prod, Complex.finrank_real_complex,
      Module.finrank_fin_fun, finrank_zero_of_subsingleton]
    norm_num
  · rw [finrank_top, Module.finrank_fin_fun]

end Lin

/-! ## 2. Holomorphic vector fields of `S²` -/

/-- **A vector field of `S²` which is complex differentiable in the two holomorphic charts and
vanishes at `e₀, e₁, e₂` is `0`** (`GWMemoir.p1k_vf_eq_zero` in terms of the readings
`p1kF ±1`). -/
theorem p1nc_vf_eq_zero {η : Section E2 sphere3}
    (hFp : Differentiable ℂ (p1kF 1 (by norm_num) η))
    (hFm : Differentiable ℂ (p1kF (-1) (by norm_num) η)) (hz : ∀ i, η (pt i) = 0) : η = 0 := by
  set Fp := p1kF 1 (by norm_num) η
  set Fm := p1kF (-1) (by norm_num) η
  have hFm0 : Fm 0 = 0 := by
    change DsigS (-1) _ _ (η _) = 0
    rw [holChart_neg_symm_zero, hz 2, map_zero]
  set g := dslope Fm 0
  have hg : Differentiable ℂ g :=
    differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hFm.differentiableOn)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuous.continuousOn
  have hFmg : ∀ w, Fm w = w * g w := fun w => by
    have := sub_smul_dslope Fm 0 w
    rw [hFm0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hbound : ∀ z : ℂ, 1 < ‖z‖ → ‖Fp z‖ ≤ M * ‖z‖ := by
    intro z hz1
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz1
    have hw0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have e : Fp z = -(z⁻¹ ^ 2)⁻¹ * Fm z⁻¹ := by
      have := p1k_F_inv η hw0
      rwa [inv_inv] at this
    rw [e, hFmg, norm_mul, norm_neg, norm_mul, norm_inv, norm_pow, norm_inv]
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hgle : ‖g z⁻¹‖ ≤ M := hM _ (by
      rw [mem_closedBall, dist_zero_right, norm_inv]
      exact (inv_lt_one_of_one_lt₀ hz1).le)
    have : (‖z‖⁻¹ ^ 2)⁻¹ * (‖z‖⁻¹ * ‖g z⁻¹‖) = ‖z‖ * ‖g z⁻¹‖ := by
      field_simp
    rw [this, mul_comm M]
    exact mul_le_mul_of_nonneg_left hgle hzpos.le
  obtain ⟨a, b, hab⟩ := p1h_affine_of_bound hFp hbound
  have src : ∀ i : Fin 3, i ≠ 2 → pt i ∈ sig.source := fun i hi =>
    (mem_sig_source_iff _).2 fun h' => hi (pt_injective h')
  have hpt : ∀ i : Fin 3, i ≠ 2 → Fp (sig (pt i)) = 0 := by
    intro i hi
    change DsigS 1 _ (sig.symm (sig (pt i))) (η (sig.symm (sig (pt i)))) = 0
    rw [sig.left_inv (src i hi), hz i, map_zero]
  have hne : sig (pt 0) ≠ sig (pt 1) := fun h' =>
    absurd (pt_injective (sig.injOn (src 0 (by decide)) (src 1 (by decide)) h')) (by decide)
  have e0 := (hab _).symm.trans (hpt 0 (by decide))
  have e1 := (hab _).symm.trans (hpt 1 (by decide))
  have ha : a = 0 := by
    have : (sig (pt 0) - sig (pt 1)) * a = 0 := by linear_combination e0 - e1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have hb : b = 0 := by subst ha; linear_combination e0
  have hFp0 : ∀ w, Fp w = 0 := fun w => by rw [hab, ha, hb]; ring
  funext y
  by_cases hy : y = pt 2
  · rw [hy, hz 2]; rfl
  · have hys := (mem_sig_source_iff y).2 hy
    have h1 := DtauS_DsigS 1 (by norm_num) (sig y) (η y)
    rw [show (holChart 1 (by norm_num : (1 : ℝ) ^ 2 = 1)).symm (sig y) = y from
      sig.left_inv hys] at h1
    have h2 : DsigS 1 (by norm_num) y (η y) = 0 := by
      have := hFp0 (sig y)
      change DsigS 1 _ (sig.symm (sig y)) (η (sig.symm (sig y))) = 0 at this
      rwa [sig.left_inv hys] at this
    rw [← h1, h2, map_zero]
    rfl

lemma p1kF_add (s : ℝ) (hs : s ^ 2 = 1) (η η' : Section E2 sphere3) :
    p1kF s hs (η + η') = p1kF s hs η + p1kF s hs η' := by
  funext w
  change DsigS s hs _ (η _ + η' _) = DsigS s hs _ (η _) + DsigS s hs _ (η' _)
  rw [map_add]

lemma p1kF_smul (s : ℝ) (hs : s ^ 2 = 1) (c : ℝ) (η : Section E2 sphere3) :
    p1kF s hs (c • η) = (c : ℂ) • p1kF s hs η := by
  funext w
  change DsigS s hs _ (c • η _) = (c : ℂ) • DsigS s hs _ (η _)
  rw [map_smul, smul_eq_mul]
  exact Complex.real_smul

lemma p1kF_zero (s : ℝ) (hs : s ^ 2 = 1) : p1kF s hs (0 : Section E2 sphere3) = 0 := by
  funext w
  change DsigS s hs _ (0 : E2) = 0
  rw [map_zero]

/-! ## 3. Holomorphic fields along `u₀` -/

/-- The restriction of a section along `u₀` to the main sphere, a vector field of `S²`. -/
def p1ncMain (η : Section E2 twoSpheres) : Section E2 sphere3 := fun y : S2 => η (Sum.inl y)

lemma p1ncMain_apply (η : Section E2 twoSpheres) (y : S2) : p1ncMain η y = η (Sum.inl y) := rfl

lemma p1ncMain_zero : p1ncMain 0 = 0 := rfl

lemma p1ncMain_add (η η' : Section E2 twoSpheres) :
    p1ncMain (η + η') = p1ncMain η + p1ncMain η' := rfl

lemma p1ncMain_smul (c : ℝ) (η : Section E2 twoSpheres) :
    p1ncMain (c • η) = c • p1ncMain η := rfl

/-- **A holomorphic field along `u₀`**: on the main sphere a vector field of `S²` which is
complex differentiable in the two holomorphic charts, and on the ghost sphere a constant. -/
def P1NCHol (η : Section E2 twoSpheres) : Prop :=
  Differentiable ℂ (p1kF 1 (by norm_num) (p1ncMain η)) ∧
    Differentiable ℂ (p1kF (-1) (by norm_num) (p1ncMain η)) ∧
    ∀ y : S2, η (Sum.inr y) = η (Sum.inr (pt 2))

/-- A locally holomorphic vector field on the main sphere (`P1KHol`) with a constant on the
ghost sphere is a holomorphic field along `u₀`. -/
theorem P1NCHol.of_khol {η : Section E2 twoSpheres} (h : P1KHol (p1ncMain η))
    (hg : ∀ y : S2, η (Sum.inr y) = η (Sum.inr (pt 2))) : P1NCHol η :=
  ⟨p1k_differentiable_F h 1 (by norm_num), p1k_differentiable_F h (-1) (by norm_num), hg⟩

theorem p1NCHol_zero : P1NCHol (0 : Section E2 twoSpheres) := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · rw [p1ncMain_zero, p1kF_zero]; exact differentiable_const 0
  · rw [p1ncMain_zero, p1kF_zero]; exact differentiable_const 0

theorem P1NCHol.add {η η' : Section E2 twoSpheres} (h : P1NCHol η) (h' : P1NCHol η') :
    P1NCHol (η + η') := by
  refine ⟨?_, ?_, fun y => ?_⟩
  · rw [p1ncMain_add, p1kF_add]; exact h.1.add h'.1
  · rw [p1ncMain_add, p1kF_add]; exact h.2.1.add h'.2.1
  · change η (Sum.inr y) + η' (Sum.inr y) = η (Sum.inr (pt 2)) + η' (Sum.inr (pt 2))
    rw [h.2.2 y, h'.2.2 y]

theorem P1NCHol.smul {η : Section E2 twoSpheres} (h : P1NCHol η) (c : ℝ) : P1NCHol (c • η) := by
  refine ⟨?_, ?_, fun y => ?_⟩
  · rw [p1ncMain_smul, p1kF_smul]; exact h.1.const_smul (c : ℂ)
  · rw [p1ncMain_smul, p1kF_smul]; exact h.2.1.const_smul (c : ℂ)
  · change c • η (Sum.inr y) = c • η (Sum.inr (pt 2))
    rw [h.2.2 y]

/-- **A holomorphic field along `u₀` with matching values at the node which vanishes at
`e₀`, `e₁` and the nodal point of the main sphere is `0`.** -/
theorem P1NCHol.eq_zero {η : Section E2 twoSpheres} (h : P1NCHol η)
    (hm : IsMatchingSection twoSpheres η) (hz : ∀ i, η (Sum.inl (pt i)) = 0) : η = 0 := by
  have hmain := p1nc_vf_eq_zero h.1 h.2.1 (fun i => hz i)
  funext x
  rcases x with y | y
  · exact congrFun hmain y
  · have h2 : (η (Sum.inl (pt 2)) : E2) = η (Sum.inr (pt 2)) := hm _ _ rfl
    rw [h.2.2 y, ← h2, hz 2]
    rfl

/-! ## 4. The holomorphic fields in `E_{u₀}` -/

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- `η_{x + x'} = η_x + η_{x'}`. -/
theorem p1NEta_add (x x' : EU 0) :
    p1NEta hA δ h0 hmono hD (x + x') =
      p1NEta hA δ h0 hmono hD x + p1NEta hA δ h0 hmono hD x' := by
  have hs := p1NEta_spec hA δ h0 hmono hD x
  have hs' := p1NEta_spec hA δ h0 hmono hD x'
  exact p1NEta_eq hA δ h0 hmono hD (x := x + x') (hs.1.add hs'.1) (hs.2.2.1.add hs'.2.2.1)

/-- `η_{c x} = c η_x`. -/
theorem p1NEta_smul (c : ℝ) (x : EU 0) :
    p1NEta hA δ h0 hmono hD (c • x) = c • p1NEta hA δ h0 hmono hD x := by
  have hs := p1NEta_spec hA δ h0 hmono hD x
  exact p1NEta_eq hA δ h0 hmono hD (x := c • x) (hs.1.smul c) (hs.2.2.1.smul c)

/-- A point of `E_{u₀}` whose section is `0` is `0`. -/
theorem p1NEta_eq_zero_iff (x : EU 0) : p1NEta hA δ h0 hmono hD x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact p1NEta_zero hA δ h0 hmono hD⟩
  have hr := (p1NEta_spec hA δ h0 hmono hD x).2.2.1
  rw [h] at hr
  have hz : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (0 : Section E2 twoSpheres) 0 := isRep_zero
  have e : x.1 = 0 :=
    Prod.ext (funext fun ik => H_ext_ae ((hr.1 ik.1 ik.2).trans (hz.1 ik.1 ik.2).symm))
      (funext fun jk => Prod.ext ((hr.2 jk.1 jk.2).1.trans (hz.2 jk.1 jk.2).1.symm)
        (H_ext_ae (((hr.2 jk.1 jk.2).2).trans ((hz.2 jk.1 jk.2).2).symm)))
  exact Subtype.ext e

/-- **The holomorphic fields in `E_{u₀}`**: the points `x` whose section `η_x` is a holomorphic
vector field on the main sphere and constant on the ghost sphere. -/
def p1ncK : Submodule ℝ (EU 0) where
  carrier := {x | P1NCHol (p1NEta hA δ h0 hmono hD x)}
  zero_mem' := by
    change P1NCHol (p1NEta hA δ h0 hmono hD 0)
    rw [p1NEta_zero]; exact p1NCHol_zero
  add_mem' {x x'} hx hx' := by
    change P1NCHol (p1NEta hA δ h0 hmono hD (x + x'))
    rw [p1NEta_add]; exact P1NCHol.add hx hx'
  smul_mem' c x hx := by
    change P1NCHol (p1NEta hA δ h0 hmono hD (c • x))
    rw [p1NEta_smul]; exact P1NCHol.smul hx c

lemma mem_p1ncK {x : EU 0} :
    x ∈ p1ncK hA δ h0 hmono hD ↔ P1NCHol (p1NEta hA δ h0 hmono hD x) := Iff.rfl

/-- **The evaluation at `e₀` and at the nodal point of the main sphere**, on the holomorphic
fields of `E_{u₀}`. -/
def p1ncKEv : p1ncK hA δ h0 hmono hD →ₗ[ℝ] E2 × E2 where
  toFun x := (p1NEta hA δ h0 hmono hD x.1 (Sum.inl (pt 0)),
    p1NEta hA δ h0 hmono hD x.1 (Sum.inl (pt 2)))
  map_add' x x' := by
    change (p1NEta hA δ h0 hmono hD (x.1 + x'.1) _, p1NEta hA δ h0 hmono hD (x.1 + x'.1) _) = _
    rw [p1NEta_add]; rfl
  map_smul' c x := by
    change (p1NEta hA δ h0 hmono hD (c • x.1) _, p1NEta hA δ h0 hmono hD (c • x.1) _) = _
    rw [p1NEta_smul]; rfl

/-- **The evaluation is injective**: a holomorphic field of `E_{u₀}` vanishes at `σ = e₁`; if it
vanishes also at `e₀` and at the nodal point, it is `0`. -/
theorem p1ncKEv_injective : Injective (p1ncKEv hA δ h0 hmono hD) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hs := p1NEta_spec hA δ h0 hmono hD x.1
  have h0' : p1NEta hA δ h0 hmono hD x.1 (Sum.inl (pt 0)) = 0 := congrArg Prod.fst hx
  have h2' : p1NEta hA δ h0 hmono hD x.1 (Sum.inl (pt 2)) = 0 := congrArg Prod.snd hx
  have hz : ∀ i : Fin 3, p1NEta hA δ h0 hmono hD x.1 (Sum.inl (pt i)) = 0 := fun i => by
    fin_cases i
    · exact h0'
    · exact hs.2.2.2
    · exact h2'
  exact Subtype.ext ((p1NEta_eq_zero_iff hA δ h0 hmono hD x.1).1
    (P1NCHol.eq_zero x.2 hs.2.1 hz))

instance p1ncK_finiteDimensional : FiniteDimensional ℝ (p1ncK hA δ h0 hmono hD) :=
  FiniteDimensional.of_injective (p1ncKEv hA δ h0 hmono hD) (p1ncKEv_injective hA δ h0 hmono hD)

/-- **`dim p1ncK ≤ 4`.** -/
theorem p1ncK_finrank_le : finrank ℝ (p1ncK hA δ h0 hmono hD) ≤ 4 := by
  have h := LinearMap.finrank_le_finrank_of_injective (p1ncKEv_injective hA δ h0 hmono hD)
  rwa [finrank_prod, finrank_euclideanSpace, Fintype.card_fin] at h

/-! ## 5. Transversality -/

/-- **The elements `(0, v)` of the kernel are holomorphic fields along `u₀`.** -/
def P1NCKerHol {F : ScBanach} (T : ScOperator ((ScBanach.const ℂ).prod EU) F) : Prop :=
  ∀ v : EU 0, T 0 ((0 : ℂ), v) = 0 → P1NCHol (p1NEta hA δ h0 hmono hD v)

/-- **Transversality at the centre of the chart**: an sc-Fredholm operator `T` of index `6` on
`ℂ ⊕ E_{u₀}` whose elements `(0, v)` of the kernel are holomorphic fields along `u₀` is onto;
its kernel has dimension `6`; the holomorphic fields of `E_{u₀}` form a space of dimension `4`,
all in the kernel; and every `a ∈ ℂ` is the first component of an element of the kernel. -/
theorem p1nc_transversal {F : ScBanach} (T : ScOperator ((ScBanach.const ℂ).prod EU) F)
    (hT : IsScFredholm T) (hidx : scIndex T = 6) (hker : P1NCKerHol hA δ h0 hmono hD T) :
    Surjective (T 0) ∧
      finrank ℝ (LinearMap.ker (T 0 : ((ScBanach.const ℂ).prod EU) 0 →ₗ[ℝ] F 0)) = 6 ∧
      finrank ℝ (p1ncK hA δ h0 hmono hD) = 4 ∧
      (∀ v ∈ p1ncK hA δ h0 hmono hD, T 0 ((0 : ℂ), v) = 0) ∧
      ∀ a : ℂ, ∃ v : EU 0, T 0 (a, v) = 0 := by
  obtain ⟨hF, -⟩ := isScFredholm_iff.1 hT
  exact p1nc_onto_of_index (V := EU 0) (F := F 0)
    (T 0 : ((ScBanach.const ℂ).prod EU) 0 →ₗ[ℝ] F 0) (p1ncK hA δ h0 hmono hD)
    ⟨hF.finite_ker, hF.finite_coker⟩ hidx (p1ncK_finrank_le hA δ h0 hmono hD) hker

end Chart

/-- **The hypotheses of the chart can be met**: an atlas with the standard neck charts, weights
and the density of the smooth sections, for which `dim p1ncK ≤ 4`. -/
theorem p1ncK_finrank_le_witness :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono),
      finrank ℝ (p1ncK hA δ h0 hmono hD) ≤ 4 := by
  obtain ⟨A, hA, -, -, hD, -⟩ := p1n_exists_chart
  exact ⟨A, hA, _, _, _, hD, p1ncK_finrank_le hA _ _ _ hD⟩

end GWMemoir
