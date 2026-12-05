import GWMemoir.TorusInvariantFormula
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the lattice `Λ` and its fundamental domains

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for the
flat torus `T^{2n} = E/Λ` with cocompact `Λ`; the computation of Definition 9.5.6 (2021 p. 439)
on the constant maps is reduced to one fundamental domain of `Λ`.

* `torusLattice_span_eq_top`: a cocompact `Λ` spans `E`; with `Λ` discrete it is a `ℤ`-lattice
  (`IsZLattice`), so it has a `ℤ`-basis, which is an `ℝ`-basis `torusZBasis` of `E`.
* `torusDomain`: the half-open parallelepiped of `torusZBasis`, a bounded measurable fundamental
  domain of `Λ` for every measure (`torusDomain_isAddFundamentalDomain`).
* **`torusIntegralFormula_hyps`**: the hypotheses of `TorusIntegralFormula` are satisfiable
  together: there are `(n, U)` controlling compactness, coordinate frames `α` of `e ↦ [ξ_e]`
  for `torusBasis`, and fundamental domains of `Λ` for its Haar measure.
* `isTorusFrame_eq`: a coordinate frame is determined by its base point, so `α (e + λ) = α e`
  for `λ ∈ Λ`; `setIntegral_fundamentalDomain_eq`: the right side of `TorusIntegralFormula` is
  the same for every fundamental domain.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Pointwise
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### `Λ` as a `ℤ`-lattice -/

section Lattice

variable (L : TorusLattice E)

/-- **A cocompact `Λ` spans `E`**: a linear form vanishing on `Λ` is bounded on `E = K + Λ`. -/
theorem torusLattice_span_eq_top (hL : L.Cocompact) :
    Submodule.span ℝ (L.Λ : Set E) = ⊤ := by
  by_contra hne
  obtain ⟨K, hK, hKΛ⟩ := hL
  obtain ⟨f, hf0, hfV⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (LinearMap.ext h)
  have hfc : Continuous f := LinearMap.continuous_of_finiteDimensional f
  obtain ⟨C, hC⟩ := (hK.image hfc).isBounded.exists_norm_le
  set t : ℝ := (C + 1) / f v with ht
  obtain ⟨w, hw, hwl⟩ := hKΛ (t • v)
  have h1 : f (t • v - w) = 0 := hfV (Submodule.subset_span hwl)
  have h2 : f (t • v) = C + 1 := by
    rw [map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hv]
  have h3 : f w = C + 1 := by rw [map_sub, h2] at h1; linarith
  have h4 := hC (f w) (mem_image_of_mem _ hw)
  rw [h3, Real.norm_eq_abs] at h4
  linarith [le_abs_self (C + 1)]

/-- `Λ` as a `ℤ`-submodule of `E`. -/
abbrev torusZ : Submodule ℤ E := L.Λ.toIntSubmodule

instance torusZ_discreteTopology : DiscreteTopology (torusZ L) :=
  torusLattice_discreteTopology L

/-- **A cocompact `Λ` is a `ℤ`-lattice** (discrete, spanning `E`). -/
theorem torusZ_isZLattice (hL : L.Cocompact) : IsZLattice ℝ (torusZ L) :=
  ⟨torusLattice_span_eq_top L hL⟩

/-- **A basis of `E` spanning `Λ` over `ℤ`.** -/
def torusZBasis (hL : L.Cocompact) :
    Module.Basis (Module.Free.ChooseBasisIndex ℤ (torusZ L)) ℝ E :=
  have := torusZ_isZLattice L hL
  have : Module.Free ℤ (torusZ L) := ZLattice.module_free ℝ (torusZ L)
  have : Module.Finite ℤ (torusZ L) := ZLattice.module_finite ℝ (torusZ L)
  (Module.Free.chooseBasis ℤ (torusZ L)).ofZLatticeBasis ℝ (torusZ L)

theorem finite_torusZBasis_index (hL : L.Cocompact) :
    Finite (Module.Free.ChooseBasisIndex ℤ (torusZ L)) := by
  have := torusZ_isZLattice L hL
  have : Module.Free ℤ (torusZ L) := ZLattice.module_free ℝ (torusZ L)
  have : Module.Finite ℤ (torusZ L) := ZLattice.module_finite ℝ (torusZ L)
  infer_instance

theorem span_torusZBasis (hL : L.Cocompact) :
    Submodule.span ℤ (range (torusZBasis L hL)) = torusZ L := by
  have := torusZ_isZLattice L hL
  have : Module.Free ℤ (torusZ L) := ZLattice.module_free ℝ (torusZ L)
  have : Module.Finite ℤ (torusZ L) := ZLattice.module_finite ℝ (torusZ L)
  exact Module.Basis.ofZLatticeBasis_span ℝ (torusZ L) _

/-- **The fundamental parallelepiped of `Λ`**: `{∑ tᵢ bᵢ | tᵢ ∈ [0, 1)}` for `b = torusZBasis`. -/
def torusDomain (hL : L.Cocompact) : Set E := ZSpan.fundamentalDomain (torusZBasis L hL)

theorem measurableSet_torusDomain (hL : L.Cocompact) : MeasurableSet (torusDomain L hL) :=
  have := finite_torusZBasis_index L hL
  ZSpan.fundamentalDomain_measurableSet _

theorem isBounded_torusDomain (hL : L.Cocompact) : Bornology.IsBounded (torusDomain L hL) :=
  have := finite_torusZBasis_index L hL
  ZSpan.fundamentalDomain_isBounded _

/-- **`torusDomain` is a fundamental domain of `Λ`** for every measure on `E`. -/
theorem torusDomain_isAddFundamentalDomain (hL : L.Cocompact) (μ : Measure E) :
    IsAddFundamentalDomain L.Λ (torusDomain L hL) μ := by
  have := finite_torusZBasis_index L hL
  refine IsAddFundamentalDomain.mk' (measurableSet_torusDomain L hL).nullMeasurableSet
    fun x => ?_
  obtain ⟨⟨v, hv⟩, hvx, huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain
    (torusZBasis L hL) x
  have hvΛ : v ∈ L.Λ := by
    have : v ∈ torusZ L := span_torusZBasis L hL ▸ hv
    exact this
  refine ⟨⟨v, hvΛ⟩, hvx, fun g hg => ?_⟩
  have hg' : (g : E) ∈ Submodule.span ℤ (range (torusZBasis L hL)) := by
    rw [span_torusZBasis L hL]; exact g.2
  have := huniq ⟨g, hg'⟩ hg
  exact Subtype.ext (congrArg Subtype.val this : (g : E) = v)

end Lattice

/-! ### The torus model -/

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "SEPT" => torusSEP L hsq hskew A δ h0 hmono d
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "sT" => dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)

open TorusModelOrient MPolyfold

/-- **A coordinate frame is determined by its base point**: two frames agree at `e` and `e'`
when `[ξ_e] = [ξ_{e'}]` (the tangent vector over a point is determined by its chart vector). -/
theorem isTorusFrame_eq {k : ℕ} (b : Module.Basis (Fin k) ℝ E)
    {α : E → Fin k → (SEPT).X.PObj.TangentSpace}
    (hα : IsTorusFrame L hsq hskew A δ h0 hmono d b α) {e e' : E}
    (h : torusCstObj L hsq hskew A δ h0 hmono d e = torusCstObj L hsq hskew A δ h0 hmono d e') :
    α e = α e' := by
  funext i
  obtain ⟨h1, h2⟩ := hα e i
  obtain ⟨h1', h2'⟩ := hα e' i
  have key : ∀ y y' : (SEPT).Obj, y = y' → ∀ v,
      chartVec (mChart L hsq hskew A δ h0 hmono d y.1 (lift L hsq hskew A δ h0 hmono d y)).isChart v
        = chartVec (mChart L hsq hskew A δ h0 hmono d y'.1
          (lift L hsq hskew A δ h0 hmono d y')).isChart v := by
    rintro y _ rfl v; rfl
  have hsrc : torusCstObj L hsq hskew A δ h0 hmono d e ∈
      (cstChart L hsq hskew A δ h0 hmono d e).φ.source := mem_lift L hsq hskew A δ h0 hmono d _
  refine chartVec_injOn (cstChart L hsq hskew A δ h0 hmono d e).isChart hsrc h1 (h1'.trans h.symm)
    ?_
  rw [h2, key _ _ h, h2']

/-- **The integrand of `TorusIntegralFormula` is `Λ`-periodic.** -/
theorem isTorusFrame_add {k : ℕ} (b : Module.Basis (Fin k) ℝ E)
    {α : E → Fin k → (SEPT).X.PObj.TangentSpace}
    (hα : IsTorusFrame L hsq hskew A δ h0 hmono d b α) (g : L.Λ) (e : E) :
    α (g +ᵥ e) = α e :=
  isTorusFrame_eq L hsq hskew A δ h0 hmono d b hα (torusCstObj_eq L hsq hskew A δ h0 hmono d (by
    change ((g : E) + e) - e ∈ L.Λ
    rw [add_sub_cancel_right]; exact g.2))

/-- **The right side of `TorusIntegralFormula` does not depend on the fundamental domain.** -/
theorem setIntegral_fundamentalDomain_eq {k : ℕ} (b : Module.Basis (Fin k) ℝ E)
    {α : E → Fin k → (SEPT).X.PObj.TangentSpace}
    (hα : IsTorusFrame L hsq hskew A δ h0 hmono d b α) (μ : Measure E)
    [VAddInvariantMeasure L.Λ E μ] (g : (Fin k → (SEPT).X.PObj.TangentSpace) → ℝ)
    {K₀ K₁ : Set E} (h₀ : IsAddFundamentalDomain L.Λ K₀ μ)
    (h₁ : IsAddFundamentalDomain L.Λ K₁ μ) :
    ∫ e in K₀, g (α e) ∂μ = ∫ e in K₁, g (α e) ∂μ :=
  have := torusLattice_countable L
  h₀.setIntegral_eq h₁ fun γ e => by
    rw [isTorusFrame_add L hsq hskew A δ h0 hmono d b hα]

include hδ in
/-- **The hypotheses of `TorusIntegralFormula` are satisfiable** (Memoir Theorem 1.12, p. 9;
Definition 9.5.6, 2021 p. 439), for cocompact `Λ`, `0 < δ₀` and `m' + 1 = dim E`: there are
`(n, U)` controlling compactness, a coordinate frame `α` of `e ↦ [ξ_e]` for `torusBasis`, and a
fundamental domain of `Λ` for its Haar measure (`torusDomain`, a bounded parallelepiped). -/
theorem torusIntegralFormula_hyps (hL : L.Cocompact) {m' : ℕ}
    (hm : m' + 1 = Module.finrank ℝ E) :
    (∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
      (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace),
        (sT).1.ControlsCompactness n U') ∧
      (∃ α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace,
        IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α) ∧
      ∃ K₀ : Set E, IsAddFundamentalDomain L.Λ K₀ (torusBasis hm).addHaar ∧
        MeasurableSet K₀ ∧ Bornology.IsBounded K₀ := by
  obtain ⟨n, U', hcc, -⟩ := torus_invariant_eq_trivial L hsq hskew A G δ h0 hmono d k' δ' hδ hL hm
    (ScMap.id (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold)
  exact ⟨⟨n, U', hcc⟩, exists_isTorusFrame L hsq hskew A G δ h0 hmono d k' δ' hδ _,
    torusDomain L hL, torusDomain_isAddFundamentalDomain L hL _, measurableSet_torusDomain L hL,
    isBounded_torusDomain L hL⟩

end GWMemoir
