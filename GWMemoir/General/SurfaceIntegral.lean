import GWMemoir.AreaPStokes
import GWMemoir.P1NAreaPos

/-!
# The integral of a `2`-form over a noded surface

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definition 1.4: the integrals `∫_C u*ω`.  The library's `NodalSurface.surfaceIntegral` is
defined through one chosen partition of unity subordinate to the charts of the atlas.  This file
gives the properties of an integral, for fields of alternating forms with integrable densities.

## Main definitions and results

* `SurfIntegrable X σ`: the chart densities of `ρ σ` are integrable for every smooth `ρ` supported in
  the chart; sums, multiples, products with smooth functions, restriction to components.
* `surfaceIntegral_add`, `surfaceIntegral_smul`, `surfaceIntegral_finsetSum`: linearity.
* `exists_partition`: a finite smooth partition of unity subordinate to a given open covering.
* **`surfaceIntegral_eq_sum`**: any finite partition of unity subordinate to charts computes the
  integral.
* `PartialBihol X Y`: a biholomorphic map between open subsets of two noded surfaces, with the
  pull-back `f*σ`; **`PartialBihol.surfaceIntegral_eq`**: `∫_S f*σ = ∫_{S'} σ` for `σ` supported in
  the image of `f`.
* `surfaceIntegral_congr_orientation`: the integral depends on `j` only through the orientation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir.General

variable {m m' : ℕ}

/-! ## 1. Integrable fields -/

/-- The densities of `ρ σ` in the charts are integrable, for smooth `ρ` supported in the chart. -/
def SurfIntegrable (X : NodalSurface m) (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) : Prop :=
  ∀ (i : X.S) (ρ : X.S → ℝ), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ →
    tsupport ρ ⊆ (extChartAt 𝓘(ℝ, E2) i).source →
    IntegrableOn (X.areaDens i fun x => ρ x • σ x) (extChartAt 𝓘(ℝ, E2) i).target

variable {X : NodalSurface m} {σ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ}

lemma areaDens_add_field (i : X.S) (σ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (y : E2) :
    X.areaDens i (fun x => σ x + τ x) y = X.areaDens i σ y + X.areaDens i τ y := by
  simp [NodalSurface.areaDens, mul_add]

lemma areaDens_smul_field (i : X.S) (c : ℝ) (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (y : E2) :
    X.areaDens i (fun x => c • σ x) y = c * X.areaDens i σ y := by
  simp only [NodalSurface.areaDens, _root_.smul_apply, smul_eq_mul]; ring

lemma areaDens_zero_field (i : X.S) (y : E2) :
    X.areaDens i (fun _ => (0 : E2 →L[ℝ] E2 →L[ℝ] ℝ)) y = 0 := by
  simp [NodalSurface.areaDens]

lemma surfIntegrable_zero : SurfIntegrable X fun _ => 0 := fun i ρ _ _ => by
  have : X.areaDens i (fun x => ρ x • (0 : E2 →L[ℝ] E2 →L[ℝ] ℝ)) = fun _ => 0 := by
    funext y; simp [NodalSurface.areaDens]
  rw [this]; exact integrableOn_zero

lemma SurfIntegrable.add (hσ : SurfIntegrable X σ) (hτ : SurfIntegrable X τ) :
    SurfIntegrable X fun x => σ x + τ x := fun i ρ hρ hs => by
  have : X.areaDens i (fun x => ρ x • (σ x + τ x)) = fun y =>
      X.areaDens i (fun x => ρ x • σ x) y + X.areaDens i (fun x => ρ x • τ x) y := by
    funext y; rw [← areaDens_add_field]; simp only [smul_add]
  rw [this]; exact (hσ i ρ hρ hs).add (hτ i ρ hρ hs)

lemma SurfIntegrable.const_smul (hσ : SurfIntegrable X σ) (c : ℝ) :
    SurfIntegrable X fun x => c • σ x := fun i ρ hρ hs => by
  have : X.areaDens i (fun x => ρ x • c • σ x) = fun y =>
      c * X.areaDens i (fun x => ρ x • σ x) y := by
    funext y; rw [← areaDens_smul_field]; simp only [smul_comm c]
  rw [this]; exact (hσ i ρ hρ hs).const_mul c

/-- A product with a smooth function is integrable. -/
lemma SurfIntegrable.smul_fun (hσ : SurfIntegrable X σ) {f : X.S → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f) : SurfIntegrable X fun x => f x • σ x :=
  fun i ρ hρ hs => by
  have : (fun x => ρ x • f x • σ x) = fun x => (ρ x * f x) • σ x := by
    funext x; rw [smul_smul]
  rw [this]
  exact hσ i _ (hρ.mul hf) ((closure_mono (support_mul_subset_left _ _)).trans hs)

lemma SurfIntegrable.finsetSum {ι : Type*} (s : Finset ι) {F : ι → X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ}
    (h : ∀ k ∈ s, SurfIntegrable X (F k)) : SurfIntegrable X fun x => ∑ k ∈ s, F k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using surfIntegrable_zero (X := X)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-! ## 2. Linearity of the integral -/

theorem surfaceIntegral_add (hσ : SurfIntegrable X σ) (hτ : SurfIntegrable X τ) :
    X.surfaceIntegral (fun x => σ x + τ x) = X.surfaceIntegral σ + X.surfaceIntegral τ := by
  obtain ⟨ρ, s, hsupp, -, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  rw [hsum, hsum, hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← NodalSurface.chartIntegral_add i (hσ i _ (ρ i).contMDiff (hsupp i))
    (hτ i _ (ρ i).contMDiff (hsupp i))]
  simp only [smul_add]

theorem surfaceIntegral_smul (c : ℝ) (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) :
    X.surfaceIntegral (fun x => c • σ x) = c * X.surfaceIntegral σ := by
  obtain ⟨ρ, s, -, -, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  rw [hsum, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [NodalSurface.chartIntegral_eq_areaDens, NodalSurface.chartIntegral_eq_areaDens,
    ← integral_const_mul]
  congr 1
  funext y
  rw [← areaDens_smul_field]
  simp only [smul_comm c]

theorem surfaceIntegral_zero : X.surfaceIntegral (fun _ => 0) = 0 := by
  have := surfaceIntegral_smul (X := X) 0 fun _ => 0
  simpa using this

theorem surfaceIntegral_finsetSum {ι : Type*} (s : Finset ι)
    {F : ι → X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (h : ∀ k ∈ s, SurfIntegrable X (F k)) :
    X.surfaceIntegral (fun x => ∑ k ∈ s, F k x) = ∑ k ∈ s, X.surfaceIntegral (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using surfaceIntegral_zero (X := X)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [surfaceIntegral_add (h a (Finset.mem_insert_self _ _))
      (SurfIntegrable.finsetSum s fun k hk => h k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => h k (Finset.mem_insert_of_mem hk)]

/-! ## 3. Partitions of unity -/

/-- **A finite smooth partition of unity** subordinate to a covering by open neighbourhoods. -/
theorem exists_partition (X : NodalSurface m) {O : X.S → Set X.S} (hO : ∀ x, IsOpen (O x))
    (hx : ∀ x, x ∈ O x) :
    ∃ (χ : X.S → X.S → ℝ) (s : Finset X.S), (∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (χ i)) ∧
      (∀ i, tsupport (χ i) ⊆ O i) ∧ ∀ z, ∑ i ∈ s, χ i z = 1 := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) (isClosed_univ (X := X.S))
    O hO fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  refine ⟨fun i => ρ i, hfin.toFinset, fun i => (ρ i).contMDiff, hρ, fun z => ?_⟩
  rw [← ρ.sum_eq_one (mem_univ z)]
  exact (finsum_eq_sum_of_support_subset _ fun i hi => hfin.mem_toFinset.2 ⟨z, hi⟩).symm

/-- A field supported in one chart: its integral is the chart integral. -/
theorem surfaceIntegral_eq_chartIntegral (halt : ∀ x a, σ x a a = 0) (hσ : SurfIntegrable X σ)
    {j : X.S} {K : Set X.S} (hKc : IsClosed K) (hK : K ⊆ (extChartAt 𝓘(ℝ, E2) j).source)
    (h0 : ∀ x ∉ K, σ x = 0) : X.surfaceIntegral σ = X.chartIntegral j σ := by
  classical
  obtain ⟨θ, hθ, hθ1, hθO, -⟩ := p1na_exists_cutoff X hKc (isOpen_extChartAt_source j) hK
  obtain ⟨ρ, s, hsupp, h1, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  rw [hsum]
  have e : σ = fun x => ∑ i ∈ s, ρ i x • σ x := by
    funext x; rw [← Finset.sum_smul, h1, one_smul]
  have hint : ∀ i ∈ s, IntegrableOn (X.areaDens j fun x => ρ i x • σ x)
      (extChartAt 𝓘(ℝ, E2) j).target := by
    intro i _
    have h := hσ j (fun x => ρ i x * θ x) ((ρ i).contMDiff.mul hθ)
      ((closure_mono (support_mul_subset_right _ _)).trans hθO)
    have e' : (fun x => (ρ i x * θ x) • σ x) = fun x => ρ i x • σ x := by
      funext x
      by_cases hx : x ∈ K
      · rw [(hθ1 x hx).self_of_nhds, mul_one]
      · rw [h0 x hx, smul_zero, smul_zero]
    rwa [e'] at h
  conv_rhs => rw [e]
  rw [NodalSurface.chartIntegral_finsetSum s j _ hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine NodalSurface.chartIntegral_change (K := tsupport (ρ i) ∩ K)
    (fun x a => by simp [halt]) (fun x hx => ⟨hsupp i hx.1, hK hx.2⟩) fun x hx => ?_
  rcases not_and_or.1 hx with h | h
  · simp [image_eq_zero_of_notMem_tsupport h]
  · simp [h0 x h]

/-- **Any partition of unity computes the integral**: for smooth `χ_k`, `k ∈ s`, with sum `1` and
`χ_k` supported in the chart at `c k`, `∫_S σ = ∑ₖ ∫_{c k} χ_k σ`. -/
theorem surfaceIntegral_eq_sum (halt : ∀ x a, σ x a a = 0) (hσ : SurfIntegrable X σ)
    {ι : Type*} (s : Finset ι) {χ : ι → X.S → ℝ} (c : ι → X.S)
    (hχ : ∀ k, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (χ k))
    (hsupp : ∀ k, tsupport (χ k) ⊆ (extChartAt 𝓘(ℝ, E2) (c k)).source)
    (h1 : ∀ z, ∑ k ∈ s, χ k z = 1) :
    X.surfaceIntegral σ = ∑ k ∈ s, X.chartIntegral (c k) fun x => χ k x • σ x := by
  have e : σ = fun x => ∑ k ∈ s, χ k x • σ x := by
    funext x; rw [← Finset.sum_smul, h1, one_smul]
  conv_lhs => rw [e]
  rw [surfaceIntegral_finsetSum s fun k _ => hσ.smul_fun (hχ k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact surfaceIntegral_eq_chartIntegral (fun x a => by simp [halt]) (hσ.smul_fun (hχ k))
    (isClosed_tsupport (χ k)) (hsupp k) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-! ## 4. Biholomorphic identifications of open subsets -/

/-- **A biholomorphic identification of an open subset of `S` with an open subset of `S'`.** -/
structure PartialBihol (X : NodalSurface m) (Y : NodalSurface m') where
  e : OpenPartialHomeomorph X.S Y.S
  smooth : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e e.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e.symm e.target
  holo : ∀ x ∈ e.source, ∀ w : E2,
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e x : E2 →L[ℝ] E2) (X.j.J x w) =
      Y.j.J (e x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e x : E2 →L[ℝ] E2) w)

namespace PartialBihol

variable {Y : NodalSurface m'}

/-- An isomorphism of noded surfaces, or any holomorphic diffeomorphism. -/
def ofDiffeo (φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞)
    (hφ : ∀ x, ∀ w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ x : E2 →L[ℝ] E2) (X.j.J x w) =
      Y.j.J (φ x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ x : E2 →L[ℝ] E2) w)) : PartialBihol X Y where
  e := φ.toHomeomorph.toOpenPartialHomeomorph
  smooth := φ.contMDiff.contMDiffOn
  smooth_symm := φ.symm.contMDiff.contMDiffOn
  holo x _ w := hφ x w

variable (f : PartialBihol X Y)

/-- The restriction to an open set. -/
def restr {U : Set X.S} (hU : IsOpen U) : PartialBihol X Y where
  e := f.e.restrOpen U hU
  smooth := f.smooth.mono fun x hx => by
    rw [OpenPartialHomeomorph.restrOpen_source] at hx; exact hx.1
  smooth_symm := f.smooth_symm.mono fun x hx => hx.1
  holo x hx w := f.holo x (by rw [OpenPartialHomeomorph.restrOpen_source] at hx; exact hx.1) w

/-- The differential. -/
def D (x : X.S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.e x

/-- The differential of the inverse. -/
def Dsymm (y : Y.S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.e.symm y

lemma mdiff {x : X.S} (hx : x ∈ f.e.source) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.e x :=
  ((f.smooth x hx).contMDiffAt (f.e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)

lemma mdiff_symm {y : Y.S} (hy : y ∈ f.e.target) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.e.symm y :=
  ((f.smooth_symm y hy).contMDiffAt (f.e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)

lemma Dsymm_D {x : X.S} (hx : x ∈ f.e.source) (w : E2) : f.Dsymm (f.e x) (f.D x w) = w := by
  have h := mfderiv_comp x (f.mdiff_symm (f.e.map_source hx)) (f.mdiff hx)
  have e : (f.e.symm ∘ f.e : X.S → X.S) =ᶠ[𝓝 x] id := by
    filter_upwards [f.e.open_source.mem_nhds hx] with z hz using f.e.left_inv hz
  rw [e.mfderiv_eq, mfderiv_id] at h
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T w) h).symm

/-- The pull-back `f*σ` of a field of bilinear forms. -/
def pull (σ : Y.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (x : X.S) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (σ (f.e x)).bilinearComp (f.D x) (f.D x)

lemma pull_apply (σ : Y.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (x : X.S) (a b : E2) :
    f.pull σ x a b = σ (f.e x) (f.D x a) (f.D x b) := rfl

variable {f} {i : X.S} {j : Y.S} {y : E2}

/-- The change of coordinates `φ_j ∘ f ∘ φ_i⁻¹` and its derivative. -/
lemma chart_deriv (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) (hx : X.areaPt i y ∈ f.e.source)
    (hj : f.e (X.areaPt i y) ∈ (extChartAt 𝓘(ℝ, E2) j).source) :
    HasFDerivAt (fun y => extChartAt 𝓘(ℝ, E2) j (f.e (X.areaPt i y)))
      ((X.areaMD (fun x => extChartAt 𝓘(ℝ, E2) j (f.e x)) (X.areaPt i y)).comp (X.areaT i y)) y ∧
    ∀ w, Y.areaT j (extChartAt 𝓘(ℝ, E2) j (f.e (X.areaPt i y)))
      (X.areaMD (fun x => extChartAt 𝓘(ℝ, E2) j (f.e x)) (X.areaPt i y) (X.areaT i y w)) =
        f.D (X.areaPt i y) (X.areaT i y w) := by
  set x := X.areaPt i y with hxdef
  have hφd := f.mdiff hx
  have hed : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) j) (f.e x) :=
    mdifferentiableAt_extChartAt ((extChartAt_source 𝓘(ℝ, E2) j) ▸ hj)
  have hgd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x => extChartAt 𝓘(ℝ, E2) j (f.e x)) x :=
    hed.comp x hφd
  refine ⟨NodalSurface.hasFDerivAt_comp_areaPt hy hgd, fun w => ?_⟩
  have hz : extChartAt 𝓘(ℝ, E2) j (f.e x) ∈ (extChartAt 𝓘(ℝ, E2) j).target :=
    (extChartAt 𝓘(ℝ, E2) j).map_source hj
  obtain ⟨hs, hse⟩ := NodalSurface.mfderiv_areaPt (X := Y) hz
  have hcomp := mfderiv_comp x hs hgd
  have e : ((extChartAt 𝓘(ℝ, E2) j).symm ∘ fun x => extChartAt 𝓘(ℝ, E2) j (f.e x)) =ᶠ[𝓝 x]
      f.e := by
    filter_upwards [(f.e.continuousAt hx).preimage_mem_nhds
      ((isOpen_extChartAt_source j).mem_nhds hj)] with z hz
    exact (extChartAt 𝓘(ℝ, E2) j).left_inv hz
  rw [e.mfderiv_eq, hse] at hcomp
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T (X.areaT i y w)) hcomp).symm

/-- The orientation signs in two charts related by a biholomorphic map. -/
lemma areaSgn_eq (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) (hx : X.areaPt i y ∈ f.e.source)
    (hj : f.e (X.areaPt i y) ∈ (extChartAt 𝓘(ℝ, E2) j).source) :
    X.areaSgn i y = SignType.sign ((X.areaMD (fun x => extChartAt 𝓘(ℝ, E2) j (f.e x))
        (X.areaPt i y)).comp (X.areaT i y)).det *
      Y.areaSgn j (extChartAt 𝓘(ℝ, E2) j (f.e (X.areaPt i y))) := by
  obtain ⟨-, hA⟩ := chart_deriv hy hx hj
  set x := X.areaPt i y with hxdef
  set z := extChartAt 𝓘(ℝ, E2) j (f.e x) with hz
  set A := (X.areaMD (fun x => extChartAt 𝓘(ℝ, E2) j (f.e x)) x).comp (X.areaT i y) with hAdef
  have hzt : z ∈ (extChartAt 𝓘(ℝ, E2) j).target := (extChartAt 𝓘(ℝ, E2) j).map_source hj
  have hzp : Y.areaPt j z = f.e x := NodalSurface.areaPt_extChartAt hj
  have hA' : ∀ w, Y.areaT j z (A w) = f.D x (X.areaT i y w) := hA
  set T' : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) x i x with hT'
  set A' : E2 →L[ℝ] E2 := T'.comp ((f.Dsymm (f.e x)).comp (Y.areaT j z)) with hA'def
  have hinv : ∀ w, A' (A w) = w := fun w => by
    simp only [hA'def, ContinuousLinearMap.comp_apply]
    rw [hA', f.Dsymm_D hx]
    exact (p1na_areaT_inv X hy w).2
  have hφ : ∀ w, f.D x (X.j.J x w) = Y.j.J (f.e x) (f.D x w) := f.holo x hx
  have hconj : X.areaJ i y (areaE 0) = A' (Y.areaJ j z (A (areaE 0))) := by
    have h1 : Y.areaT j z (Y.areaJ j z (A (areaE 0))) =
        Y.j.J (f.e x) (Y.areaT j z (A (areaE 0))) := by
      have h := (p1na_areaT_inv Y hzt (Y.j.J (Y.areaPt j z) (Y.areaT j z (A (areaE 0))))).1
      rw [← hzp]; exact h
    simp only [hA'def, ContinuousLinearMap.comp_apply]
    rw [h1, hA', ← hφ, f.Dsymm_D hx]
    rfl
  have h := area_sign_conj (Y.areaJ j z) A A' (NodalSurface.areaJ_sq hzt) hinv
  unfold NodalSurface.areaSgn
  rw [hconj]
  exact h

/-- The densities in two charts related by a biholomorphic map. -/
lemma areaDens_eq {σ : Y.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (halt : ∀ x a, σ x a a = 0)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) (hx : X.areaPt i y ∈ f.e.source)
    (hj : f.e (X.areaPt i y) ∈ (extChartAt 𝓘(ℝ, E2) j).source) :
    X.areaDens i (f.pull σ) y = |((X.areaMD (fun x => extChartAt 𝓘(ℝ, E2) j (f.e x))
        (X.areaPt i y)).comp (X.areaT i y)).det| *
        Y.areaDens j σ (extChartAt 𝓘(ℝ, E2) j (f.e (X.areaPt i y))) := by
  obtain ⟨-, hA⟩ := chart_deriv hy hx hj
  have hs := areaSgn_eq hy hx hj
  set x := X.areaPt i y with hxdef
  set z := extChartAt 𝓘(ℝ, E2) j (f.e x) with hz
  set A := (X.areaMD (fun x => extChartAt 𝓘(ℝ, E2) j (f.e x)) x).comp (X.areaT i y) with hAdef
  have hzp : Y.areaPt j z = f.e x := NodalSurface.areaPt_extChartAt hj
  have hB := area_bilin_comp ((σ (f.e x)).bilinearComp (Y.areaT j z) (Y.areaT j z))
    (fun a => halt _ _) A
  simp only [ContinuousLinearMap.bilinearComp_apply] at hB
  have hA' : ∀ w, Y.areaT j z (A w) = f.D x (X.areaT i y w) := hA
  simp only [NodalSurface.areaDens]
  rw [hs, hzp, ← hxdef, pull_apply, ← hA', ← hA', hB, ← sign_mul_self A.det]
  ring

/-- **The change of variables** for a field `σ` on `S'` supported in a set `K` in the domain of the
chart at `j`, with `f⁻¹(K)` in the domain of the chart at `i`, and the field `τ` on `S` which is
`f*σ` on the domain of `f` and `0` off `f⁻¹(K)`. -/
theorem chartIntegral_eq {σ : Y.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (halt : ∀ x a, σ x a a = 0)
    {τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (hτ : ∀ x ∈ f.e.source, τ x = f.pull σ x)
    (hτ0 : ∀ x ∉ f.e.source, τ x = 0)
    {K : Set Y.S} (hKt : K ⊆ f.e.target) (hKj : K ⊆ (extChartAt 𝓘(ℝ, E2) j).source)
    (hKi : ∀ z ∈ K, f.e.symm z ∈ (extChartAt 𝓘(ℝ, E2) i).source) (h0 : ∀ x ∉ K, σ x = 0) :
    X.chartIntegral i τ = Y.chartIntegral j σ := by
  set ei := extChartAt 𝓘(ℝ, E2) i with hei
  set ej := extChartAt 𝓘(ℝ, E2) j with hej
  set s := ei.target ∩ X.areaPt i ⁻¹' (f.e.source ∩ f.e ⁻¹' ej.source) with hs
  have hso : IsOpen s := (continuousOn_extChartAt_symm i).isOpen_inter_preimage
    (isOpen_extChartAt_target i) (f.e.isOpen_inter_preimage (isOpen_extChartAt_source j))
  set g : E2 → E2 := fun y => ej (f.e (X.areaPt i y)) with hg
  set g' : E2 → E2 →L[ℝ] E2 := fun y =>
    (X.areaMD (fun x => ej (f.e x)) (X.areaPt i y)).comp (X.areaT i y) with hg'
  have hderiv : ∀ y ∈ s, HasFDerivWithinAt g (g' y) s y := fun y hy =>
    (chart_deriv hy.1 hy.2.1 hy.2.2).1.hasFDerivWithinAt
  have hinj : InjOn g s := by
    intro y₁ h₁ y₂ h₂ he
    exact NodalSurface.areaPt_injOn h₁.1 h₂.1
      (f.e.injOn h₁.2.1 h₂.2.1 (ej.injOn h₁.2.2 h₂.2.2 he))
  have himg : g '' s ⊆ ej.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact ej.map_source hy.2.2
  have hzj : ∀ y ∈ ej.target \ g '' s, Y.areaDens j σ y = 0 := by
    intro y hy
    have hK' : Y.areaPt j y ∉ K := by
      intro hk
      have hk' := hKi _ hk
      have hpt : X.areaPt i (ei (f.e.symm (Y.areaPt j y))) = f.e.symm (Y.areaPt j y) :=
        NodalSurface.areaPt_extChartAt hk'
      have hr := f.e.right_inv (hKt hk)
      refine hy.2 ⟨ei (f.e.symm (Y.areaPt j y)), ⟨ei.map_source hk', ?_⟩, ?_⟩
      · rw [mem_preimage, hpt]
        exact ⟨f.e.map_target (hKt hk), by rw [mem_preimage, hr]; exact hKj hk⟩
      · simp only [hg]
        rw [hpt, hr]
        exact NodalSurface.extChartAt_areaPt hy.1
    simp [NodalSurface.areaDens, h0 _ hK']
  have hzi : ∀ y ∈ ei.target \ s, X.areaDens i τ y = 0 := by
    intro y hy
    by_cases hx : X.areaPt i y ∈ f.e.source
    · have hK' : f.e (X.areaPt i y) ∉ K := fun hk => hy.2 ⟨hy.1, hx, hKj hk⟩
      simp [NodalSurface.areaDens, hτ _ hx, pull, h0 _ hK']
    · simp [NodalSurface.areaDens, hτ0 _ hx]
  have hid : ∀ y ∈ s, X.areaDens i τ y = |(g' y).det| • Y.areaDens j σ (g y) := fun y hy => by
    have : X.areaDens i τ y = X.areaDens i (f.pull σ) y := by
      simp only [NodalSurface.areaDens, hτ _ hy.2.1]
    rw [this]
    exact areaDens_eq halt hy.1 hy.2.1 hy.2.2
  rw [NodalSurface.chartIntegral_eq_areaDens, NodalSurface.chartIntegral_eq_areaDens,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_extChartAt_target j).measurableSet
      himg hzj,
    integral_image_eq_integral_abs_det_fderiv_smul volume hso.measurableSet hderiv hinj,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_extChartAt_target i).measurableSet
      inter_subset_left hzi]
  exact setIntegral_congr_fun hso.measurableSet hid

open Classical in
/-- `χ ∘ f` on the domain of `f`, extended by `v`. -/
def ext {F : Type*} (f : PartialBihol X Y) (χ : Y.S → F) (v : F) (x : X.S) : F :=
  if x ∈ f.e.source then χ (f.e x) else v

lemma ext_of_mem {F : Type*} {χ : Y.S → F} {v : F} {x : X.S} (hx : x ∈ f.e.source) :
    f.ext χ v x = χ (f.e x) := if_pos hx

lemma ext_of_notMem {F : Type*} {χ : Y.S → F} {v : F} {x : X.S} (hx : x ∉ f.e.source) :
    f.ext χ v x = v := if_neg hx

/-- The inverse image of a compact set in the image of `f` is closed in `S`. -/
lemma isClosed_symm_image {K : Set Y.S} (hK : IsClosed K) (hKt : K ⊆ f.e.target) :
    IsClosed (f.e.symm '' K) :=
  (hK.isCompact.image_of_continuousOn (f.e.continuousOn_symm.mono hKt)).isClosed

/-- `χ ∘ f`, extended by `0`, is smooth if the support of `χ` lies in the image of `f`. -/
lemma contMDiff_ext {χ : Y.S → ℝ} (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ)
    (h : tsupport χ ⊆ f.e.target) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (f.ext χ 0) ∧ tsupport (f.ext χ 0) ⊆ f.e.symm '' tsupport χ := by
  have hcl := f.isClosed_symm_image (isClosed_tsupport χ) h
  have h0 : ∀ x ∉ f.e.symm '' tsupport χ, f.ext χ 0 x = 0 := by
    intro x hx
    by_cases hxs : x ∈ f.e.source
    · rw [ext_of_mem hxs]
      exact image_eq_zero_of_notMem_tsupport fun h' => hx ⟨_, h', f.e.left_inv hxs⟩
    · exact ext_of_notMem hxs
  refine ⟨fun x => ?_, closure_minimal (fun x hx => by_contra fun h' => hx (h0 x h')) hcl⟩
  by_cases hxs : x ∈ f.e.source
  · refine ((hχ _).comp x ((f.smooth x hxs).contMDiffAt
      (f.e.open_source.mem_nhds hxs))).congr_of_eventuallyEq ?_
    filter_upwards [f.e.open_source.mem_nhds hxs] with z hz using ext_of_mem hz
  · have hx : x ∉ f.e.symm '' tsupport χ := by
      rintro ⟨y, hy, rfl⟩
      exact hxs (f.e.map_target (h hy))
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hx] with z hz using h0 z hz

/-- **Invariance of the integral**: `∫_S τ = ∫_{S'} σ` if `σ` vanishes off a closed set `K` in the
image of `f`, `τ = f*σ` on the domain of `f`, and `τ = 0` elsewhere. -/
theorem surfaceIntegral_eq (f : PartialBihol X Y) {σ : Y.S → E2 →L[ℝ] E2 →L[ℝ] ℝ}
    (halt : ∀ x a, σ x a a = 0) (hσ : SurfIntegrable Y σ) {τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ}
    (haltτ : ∀ x a, τ x a a = 0) (hτi : SurfIntegrable X τ)
    (hτ : ∀ x ∈ f.e.source, τ x = f.pull σ x) (hτ0 : ∀ x ∉ f.e.source, τ x = 0)
    {K : Set Y.S} (hK : IsClosed K) (hKt : K ⊆ f.e.target) (h0 : ∀ x ∉ K, σ x = 0) :
    X.surfaceIntegral τ = Y.surfaceIntegral σ := by
  classical
  obtain ⟨χ, s, h1, h2, h3⟩ := exists_partition Y
    (O := fun k => if k ∈ K then (extChartAt 𝓘(ℝ, E2) k).source ∩
        (f.e.target ∩ f.e.symm ⁻¹' (extChartAt 𝓘(ℝ, E2) (f.e.symm k)).source)
      else Kᶜ)
    (fun k => by
      split_ifs
      · exact (isOpen_extChartAt_source k).inter
          (f.e.symm.isOpen_inter_preimage (isOpen_extChartAt_source _))
      · exact hK.isOpen_compl)
    fun k => by
      split_ifs with hk
      · exact ⟨mem_extChartAt_source k, hKt hk, mem_extChartAt_source _⟩
      · exact hk
  have h2K : ∀ k ∈ K, tsupport (χ k) ⊆ (extChartAt 𝓘(ℝ, E2) k).source ∩
      (f.e.target ∩ f.e.symm ⁻¹' (extChartAt 𝓘(ℝ, E2) (f.e.symm k)).source) := fun k hk => by
    have := h2 k; rwa [if_pos hk] at this
  have h2K' : ∀ k ∉ K, ∀ y, χ k y • σ y = 0 := fun k hk y => by
    by_cases hy : y ∈ tsupport (χ k)
    · have := h2 k hy
      rw [if_neg hk] at this
      rw [h0 y this, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have eσ : σ = fun y => ∑ k ∈ s, χ k y • σ y := by
    funext y; rw [← Finset.sum_smul, h3, one_smul]
  set τ' : Y.S → X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun k x =>
    (if k ∈ K then f.ext (χ k) 0 x else 0) • τ x with hτ'
  have eτ : τ = fun x => ∑ k ∈ s, τ' k x := by
    funext x
    by_cases hx : x ∈ f.e.source
    · have hterm : ∀ k ∈ s, τ' k x = χ k (f.e x) • τ x := fun k _ => by
        simp only [hτ']
        split_ifs with hk
        · rw [ext_of_mem hx]
        · rw [hτ x hx, zero_smul]
          ext a b
          have := congrArg (fun T : E2 →L[ℝ] E2 →L[ℝ] ℝ => T (f.D x a) (f.D x b))
            (h2K' k hk (f.e x))
          exact this.symm
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, h3, one_smul]
    · simp only [hτ', hτ0 x hx, smul_zero, Finset.sum_const_zero]
  have hτ'i : ∀ k ∈ s, SurfIntegrable X (τ' k) := fun k _ => by
    simp only [hτ']
    split_ifs with hk
    · exact hτi.smul_fun (contMDiff_ext (h1 k) fun y hy => (h2K k hk hy).2.1).1
    · simpa using surfIntegrable_zero (X := X)
  conv_lhs => rw [eτ]
  conv_rhs => rw [eσ]
  rw [surfaceIntegral_finsetSum s hτ'i, surfaceIntegral_finsetSum s fun k _ => hσ.smul_fun (h1 k)]
  refine Finset.sum_congr rfl fun k hks => ?_
  by_cases hk : k ∈ K
  · have hsub := h2K k hk
    obtain ⟨-, hts⟩ := contMDiff_ext (h1 k) fun y hy => (hsub hy).2.1
    have hcl := f.isClosed_symm_image (isClosed_tsupport (χ k)) fun y hy => (hsub hy).2.1
    rw [surfaceIntegral_eq_chartIntegral (j := k) (fun x a => by simp [halt])
        (hσ.smul_fun (h1 k)) (isClosed_tsupport (χ k)) (fun y hy => (hsub hy).1) fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, zero_smul],
      surfaceIntegral_eq_chartIntegral (j := f.e.symm k) (K := f.e.symm '' tsupport (χ k))
        (fun x a => by
          simp only [hτ', _root_.smul_apply, haltτ, smul_zero]) (hτ'i k hks) hcl
        (by rintro _ ⟨y, hy, rfl⟩; exact (hsub hy).2.2) fun x hx => by
          simp only [hτ', if_pos hk]
          rw [image_eq_zero_of_notMem_tsupport fun h => hx (hts h), zero_smul]]
    refine chartIntegral_eq (f := f) (K := tsupport (χ k)) (fun x a => by simp [halt])
      (fun x hx => ?_) (fun x hx => ?_) (fun y hy => (hsub hy).2.1) (fun y hy => (hsub hy).1)
      (fun y hy => (hsub hy).2.2) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    · simp only [hτ', if_pos hk]
      rw [ext_of_mem hx, hτ x hx]
      rfl
    · simp only [hτ', hτ0 x hx, smul_zero]
  · have e1 : τ' k = fun _ => 0 := by
      funext x; simp only [hτ', if_neg hk, zero_smul]
    have e2 : (fun x => χ k x • σ x) = fun _ => 0 := funext fun y => h2K' k hk y
    rw [e1, e2, surfaceIntegral_zero, surfaceIntegral_zero]

end PartialBihol

/-! ## 5. Another complex structure of the same orientation -/

/-- The integral depends on the complex structure only through the orientation. -/
theorem surfaceIntegral_congr_orientation (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ)
    (k : AlmostComplexStructure E2 X.S)
    (hk : ∀ i, ∀ y ∈ (extChartAt 𝓘(ℝ, E2) i).target,
      NodalSurface.areaSgn { X with j := k } i y = X.areaSgn i y) :
    NodalSurface.surfaceIntegral { X with j := k } σ = X.surfaceIntegral σ := by
  unfold NodalSurface.surfaceIntegral
  refine finsum_congr fun i => ?_
  rw [NodalSurface.chartIntegral_eq_areaDens, NodalSurface.chartIntegral_eq_areaDens]
  refine setIntegral_congr_fun (isOpen_extChartAt_target i).measurableSet fun y hy => ?_
  have h := hk i y hy
  simp only [NodalSurface.areaDens, h]
  rfl

end GWMemoir.General
