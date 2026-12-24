import GWMemoir.General.LinearCRIndex
import GWMemoir.General.ExponentialData

/-!
# Homotopy invariance of the index of the linearized operator

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 and Theorem 4.6.
The index of an operator of Cauchy–Riemann type along `u` with respect to `J` does not change under
continuous deformations of `u`, of `J` and of the zeroth-order term.

* `BundleIso.ofUnits`: isomorphisms of complex bundles from smooth families of invertible maps.
* `BundleIso.ofStructures`: `½ (1 - 𝒥' 𝒥)` for two complex structures on `u^*TQ`.
* `BundleIso.ofClose`: the two-point transport `Γ(u'(y), u(y))` for close maps.
* `IsContinuousFamily`: continuous families of almost complex structures.
* **`CROperator.index_eq_of_homotopy`**: the index is constant along a family `(u_p, J_p, D_p)`
  parametrized by a preconnected space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir.General

open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q']
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {u' : X.S → Q'}

/-! ## 1. Readings of families of linear maps -/

section Read

variable {S : Type} {f : S → Q} {g : S → Q'} {T Ti : S → E →L[ℝ] E}

/-- The reading of the preferred charts is Mathlib's `inTangentCoordinates`. -/
lemma inTC_eq_homRead {x₀ x : S} (hx : f x ∈ (chartAt E (f x₀)).source)
    (hy : g x ∈ (chartAt E (g x₀)).source) :
    inTC f g T x₀ x = homRead f g T (chartAt E (f x₀)) (chartAt E (g x₀)) x := by
  rw [inTC, inTangentCoordinates_eq _ _ _ hx hy]
  ext v
  have hx' : f x ∈ (extChartAt 𝓘(ℝ, E) (f x₀)).source := by rwa [extChartAt_source]
  have h1 : tangentCoordChange 𝓘(ℝ, E) (f x₀) (f x) (f x) v =
      rdInv (chartAt E (f x₀)) (f x) v := by
    rw [← rdInv_rd (HolAtlas.chartAt_mem (f x₀)) hx (tangentCoordChange 𝓘(ℝ, E) (f x₀) (f x) (f x) v),
      ← tcc_eq_rd hx]
    congr 1
    exact (tangentCoordChange_comp ⟨⟨hx', mem_extChartAt_source _⟩, hx'⟩).trans
      (tangentCoordChange_self hx')
  change tangentCoordChange 𝓘(ℝ, E) (g x) (g x₀) (g x)
    (T x (tangentCoordChange 𝓘(ℝ, E) (f x₀) (f x) (f x) v)) = _
  rw [h1, tcc_eq_rd hy]; rfl

lemma homRead_one {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {x : S} (hx : f x ∈ ψ.source) :
    homRead f f (fun _ => ContinuousLinearMap.id ℝ E) ψ ψ x = 1 :=
  ContinuousLinearMap.ext fun v => rd_rdInv hψ hx v

/-- The inverse is read by the inverse. -/
lemma homRead_inverse {ψ : OpenPartialHomeomorph Q E} {ψ' : OpenPartialHomeomorph Q' E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q')
    {x : S} (hx : f x ∈ ψ.source) (hx' : g x ∈ ψ'.source) (h1 : ∀ v, Ti x (T x v) = v)
    (h2 : ∀ v, T x (Ti x v) = v) :
    IsUnit (homRead f g T ψ ψ' x) ∧
      homRead g f Ti ψ' ψ x = Ring.inverse (homRead f g T ψ ψ' x) := by
  have e1 : homRead f g T ψ ψ' x * homRead g f Ti ψ' ψ x = 1 := by
    ext v
    change rd ψ' (g x) (T x (rdInv ψ (f x) (rd ψ (f x) (Ti x (rdInv ψ' (g x) v))))) = v
    rw [rdInv_rd hψ hx, h2, rd_rdInv hψ' hx']
  have e2 : homRead g f Ti ψ' ψ x * homRead f g T ψ ψ' x = 1 := by
    ext v
    change rd ψ (f x) (Ti x (rdInv ψ' (g x) (rd ψ' (g x) (T x (rdInv ψ (f x) v))))) = v
    rw [rdInv_rd hψ' hx', h1, rd_rdInv hψ hx]
  let U : (E →L[ℝ] E)ˣ := ⟨_, _, e1, e2⟩
  exact ⟨U.isUnit, (Ring.inverse_unit U).symm⟩

/-- Invertibility can be read in charts. -/
lemma isUnit_of_homRead {ψ : OpenPartialHomeomorph Q E} {ψ' : OpenPartialHomeomorph Q' E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q')
    {x : S} (hx : f x ∈ ψ.source) (hx' : g x ∈ ψ'.source)
    (h : IsUnit (homRead f g T ψ ψ' x)) : IsUnit (T x) := by
  obtain ⟨U, hU⟩ := h
  have e1 : ∀ v, homRead f g T ψ ψ' x ((U⁻¹).1 v) = v := fun v => by
    rw [← hU]; exact congrArg (fun L : E →L[ℝ] E => L v) U.mul_inv
  have e2 : ∀ v, (U⁻¹).1 (homRead f g T ψ ψ' x v) = v := fun v => by
    rw [← hU]; exact congrArg (fun L : E →L[ℝ] E => L v) U.inv_mul
  let V : E →L[ℝ] E := (rdInv ψ (f x)).comp ((U⁻¹).1.comp (rd ψ' (g x)))
  have k1 : T x * V = 1 := by
    ext v
    change T x (rdInv ψ (f x) ((U⁻¹).1 (rd ψ' (g x) v))) = v
    have h1 := e1 (rd ψ' (g x) v)
    change rd ψ' (g x) (T x (rdInv ψ (f x) ((U⁻¹).1 (rd ψ' (g x) v)))) = _ at h1
    rw [← rdInv_rd hψ' hx' (T x _), h1, rdInv_rd hψ' hx']
  have k2 : V * T x = 1 := by
    ext v
    change rdInv ψ (f x) ((U⁻¹).1 (rd ψ' (g x) (T x v))) = v
    rw [← homRead_apply hψ hx, e2, rdInv_rd hψ hx]
  exact ⟨⟨T x, V, k1, k2⟩, rfl⟩

end Read

/-- **Smoothness does not depend on the charts.** -/
lemma contMDiffAt_homRead_change (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u') {T : X.S → E →L[ℝ] E} {y : X.S}
    {ψ₀ ψ : OpenPartialHomeomorph Q E} {ψ₀' ψ' : OpenPartialHomeomorph Q' E}
    (h₀ : ψ₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy₀ : u y ∈ ψ₀.source)
    (h₀' : ψ₀' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q') (hy₀' : u' y ∈ ψ₀'.source)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : u y ∈ ψ.source)
    (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q') (hy' : u' y ∈ ψ'.source)
    (h : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ (homRead u u' T ψ₀ ψ₀') y) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ (homRead u u' T ψ ψ') y := by
  refine ((smoothNear_chg hu' h₀' hψ' hy₀' hy').self_of_nhds.clm_comp
    (h.clm_comp (smoothNear_chg hu hψ h₀ hy hy₀).self_of_nhds)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_source hu.continuous hy₀, eventually_source hu.continuous hy,
    eventually_source hu'.continuous hy₀', eventually_source hu'.continuous hy'] with z h1 h2 h3 h4
  ext v
  have e1 := rd_trans hψ h₀ h2 h1 (rdInv ψ (u z) v)
  rw [rd_rdInv hψ h2] at e1
  change rd ψ' (u' z) (T z (rdInv ψ (u z) v)) =
    chg ψ₀' ψ' (ψ₀' (u' z)) (homRead u u' T ψ₀ ψ₀' z (chg ψ ψ₀ (ψ (u z)) v))
  rw [← e1, homRead_apply h₀ h1, ← rd_trans h₀' hψ' h3 h4]

/-! ## 2. Constructions of isomorphisms -/

namespace BundleIso

/-- **Smooth families of invertible complex linear maps.** -/
def ofUnits {JJ : ComplexAlong (E := E) u} {JJ' : ComplexAlong (E := E) u'}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u')
    (T : X.S → E →L[ℝ] E) (hT : ∀ y, IsUnit (T y))
    (comm : ∀ y v, T y (JJ.J y v) = JJ'.J y (T y v))
    (smooth : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞
      (homRead u u' T (chartAt E (u y)) (chartAt E (u' y))) y)
    (matching : ∀ x y, s(x, y) ∈ X.nodes → T x = T y) : BundleIso JJ JJ' := by
  have h1 : ∀ y v, Ring.inverse (T y) (T y v) = v := fun y v =>
    congrArg (fun L : E →L[ℝ] E => L v) (Ring.inverse_mul_cancel _ (hT y))
  have h2 : ∀ y v, T y (Ring.inverse (T y) v) = v := fun y v =>
    congrArg (fun L : E →L[ℝ] E => L v) (Ring.mul_inverse_cancel _ (hT y))
  have h3 : ∀ y, ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u y ∈ ψ.source →
      ∀ ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q', u' y ∈ ψ'.source →
        ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ (homRead u u' T ψ ψ') y :=
    fun y ψ hψ hy ψ' hψ' hy' => contMDiffAt_homRead_change hu hu' (HolAtlas.chartAt_mem (u y))
      (mem_chart_source E _) (HolAtlas.chartAt_mem (u' y)) (mem_chart_source E _) hψ hy hψ' hy'
      (smooth y)
  exact
    { T := T
      Ti := fun y => Ring.inverse (T y)
      left_inv := h1
      right_inv := h2
      comm := comm
      smooth := h3
      smooth_inv := fun y ψ hψ hy ψ' hψ' hy' => by
        obtain ⟨⟨U, hU⟩, -⟩ := homRead_inverse (f := u) (g := u') (T := T)
          (Ti := fun y => Ring.inverse (T y)) hψ hψ' hy hy' (h1 y) (h2 y)
        have h4 : ContDiffAt ℝ ∞ Ring.inverse (homRead u u' T ψ ψ' y) := by
          rw [← hU]; exact contDiffAt_ringInverse ℝ U
        refine (h4.contMDiffAt.comp y (h3 y ψ hψ hy ψ' hψ' hy')).congr_of_eventuallyEq ?_
        filter_upwards [eventually_source hu.continuous hy, eventually_source hu'.continuous hy']
          with z hz hz'
        exact (homRead_inverse (f := u) (g := u') (T := T) (Ti := fun y => Ring.inverse (T y))
          hψ hψ' hz hz' (h1 z) (h2 z)).2
      matching := matching }

/-- `½ (1 - J' J)`, complex linear from `J` to `J'`. -/
def gaugeOf (J J' : E →L[ℝ] E) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E - J'.comp J)

lemma gaugeOf_comm {J J' : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) (hJ' : ∀ v, J' (J' v) = -v) (v : E) :
    gaugeOf J J' (J v) = J' (gaugeOf J J' v) := by
  change (1 / 2 : ℝ) • (J v - J' (J (J v))) = J' ((1 / 2 : ℝ) • (v - J' (J v)))
  rw [hJ, map_smul, map_sub, hJ', map_neg, sub_neg_eq_add, sub_neg_eq_add, add_comm]

lemma gaugeOf_self {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) :
    gaugeOf J J = ContinuousLinearMap.id ℝ E := by
  ext v
  change (1 / 2 : ℝ) • (v - J (J v)) = v
  rw [hJ]; module

lemma homRead_gaugeOf {S : Type} {f : S → Q} {J J' : S → E →L[ℝ] E} {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {x : S} (hx : f x ∈ ψ.source) :
    homRead f f (fun z => gaugeOf (J z) (J' z)) ψ ψ x =
      gaugeOf (homRead f f J ψ ψ x) (homRead f f J' ψ ψ x) := by
  ext v
  change rd ψ (f x) ((1 / 2 : ℝ) • (rdInv ψ (f x) v - J' x (J x (rdInv ψ (f x) v)))) =
    (1 / 2 : ℝ) • (v - rd ψ (f x) (J' x (rdInv ψ (f x) (rd ψ (f x) (J x (rdInv ψ (f x) v))))))
  rw [map_smul, map_sub, rd_rdInv hψ hx, rdInv_rd hψ hx]

/-- **Two complex structures on `u^*TQ`** for which `½ (1 - 𝒥' 𝒥)` is invertible. -/
def ofStructures (JJ JJ' : ComplexAlong (E := E) u) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hunit : ∀ y, IsUnit (gaugeOf (JJ.J y) (JJ'.J y)))
    (hm : ∀ x y, s(x, y) ∈ X.nodes → JJ.J x = JJ.J y ∧ JJ'.J x = JJ'.J y) : BundleIso JJ JJ' :=
  ofUnits hu hu (fun y => gaugeOf (JJ.J y) (JJ'.J y)) hunit
    (fun y v => gaugeOf_comm (JJ.sq y) (JJ'.sq y) v)
    (fun y => by
      have hψ := HolAtlas.chartAt_mem (E := E) (u y)
      have hy := mem_chart_source E (u y)
      have h1 := JJ.smooth y _ hψ hy
      have h2 := JJ'.smooth y _ hψ hy
      have h3 : ContDiff ℝ ∞ fun L : E →L[ℝ] E => (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E - L) :=
        (contDiff_const.sub contDiff_id).const_smul _
      refine (h3.contMDiff.contMDiffAt.comp y (h2.clm_comp h1)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_source hu.continuous hy] with z hz using homRead_gaugeOf hψ hz)
    fun x y h => by rw [(hm x y h).1, (hm x y h).2]

/-- **Close maps**: the two-point transport. -/
def ofClose {u' : X.S → Q} {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g)
    (J : AlmostComplexStructure E Q) (hunit : ∀ x, metricNorm g x < ρ.ε →
      IsUnit (L.transport J x.proj x.2))
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u')
    (hn : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (hn' : ∀ x y, s(x, y) ∈ X.nodes → u' x = u' y)
    (hclose : ∀ y, (u y, u' y) ∈ ρ.pair.target) :
    BundleIso (ComplexAlong.of J hu) (ComplexAlong.of J hu') :=
  ofUnits hu hu' (fun y => pairTransport ρ J (u y, u' y))
    (fun y => hunit _ (ρ.metricNorm_log (hclose y)))
    (fun y v => congrArg (fun T : E →L[ℝ] E => T v) (pairTransport_comp_J ρ J (hclose y)))
    (fun y => by
      have h1 := (contMDiffAt_pairTransport ρ J (hclose y)).comp y ((hu y).prodMk (hu' y))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_source hu.continuous (mem_chart_source E (u y)),
        eventually_source hu'.continuous (mem_chart_source E (u' y))] with z hz hz'
      exact (inTC_eq_homRead (S := Q × Q) (f := Prod.fst) (g := Prod.snd)
        (T := pairTransport ρ J) (x₀ := (u y, u' y)) (x := (u z, u' z)) hz hz').symm)
    fun x y h => by rw [hn x y h, hn' x y h]

end BundleIso

/-! ## 3. Homotopies -/

/-- **A continuous family of almost complex structures**, in the coordinates of `TQ`. -/
def IsContinuousFamily {P : Type} [TopologicalSpace P] (J : P → AlmostComplexStructure E Q) : Prop :=
  ∀ (p₀ : P) (q₀ : Q), ContinuousAt (fun z : P × Q =>
    inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id (J z.1).J q₀ z.2) (p₀, q₀)

lemma isContinuousFamily_const {P : Type} [TopologicalSpace P] (J : AlmostComplexStructure E Q) :
    IsContinuousFamily fun _ : P => J := fun p₀ q₀ =>
  ContinuousAt.comp (f := Prod.snd) (x := (p₀, q₀)) (J.smooth q₀).continuousAt continuousAt_snd

/-- For a continuous family on a compact manifold, `½ (1 - J_p J_{p₀})` is invertible everywhere, for
`p` close to `p₀`. -/
theorem IsContinuousFamily.eventually_isUnit [CompactSpace Q] {P : Type} [TopologicalSpace P]
    {J : P → AlmostComplexStructure E Q} (hJ : IsContinuousFamily J) (p₀ : P) :
    ∀ᶠ p in 𝓝 p₀, ∀ q, IsUnit (BundleIso.gaugeOf ((J p₀).J q) ((J p).J q)) := by
  have key : ∀ q₀ ∈ (univ : Set Q), ∀ᶠ z : P × Q in 𝓝 (p₀, q₀),
      IsUnit (BundleIso.gaugeOf ((J p₀).J z.2) ((J z.1).J z.2)) := fun q₀ _ => by
    have hψ := HolAtlas.chartAt_mem (E := E) q₀
    have hq := mem_chart_source E q₀
    set R : P → Q → E →L[ℝ] E := fun p q =>
      homRead id id (J p).J (chartAt E q₀) (chartAt E q₀) q
    have hsrc : ∀ᶠ z : P × Q in 𝓝 (p₀, q₀), z.2 ∈ (chartAt E q₀).source :=
      continuousAt_snd.eventually ((chartAt E q₀).open_source.mem_nhds hq)
    have h1 : ContinuousAt (fun z : P × Q => R z.1 z.2) (p₀, q₀) := by
      refine (hJ p₀ q₀).congr ?_
      filter_upwards [hsrc] with z hz
      exact inTC_eq_homRead (f := id) (g := id) (x₀ := q₀) hz hz
    have h2 : ContinuousAt (fun z : P × Q => R p₀ z.2) (p₀, q₀) :=
      ContinuousAt.comp (f := fun z : P × Q => (p₀, z.2)) (x := (p₀, q₀)) h1 (by fun_prop)
    have h3 : ContinuousAt (fun z : P × Q => BundleIso.gaugeOf (R p₀ z.2) (R z.1 z.2)) (p₀, q₀) :=
      (continuousAt_const (y := ContinuousLinearMap.id ℝ E) |>.sub (h1.clm_comp h2)).const_smul
        (1 / 2 : ℝ)
    have h4 : BundleIso.gaugeOf (R p₀ q₀) (R p₀ q₀) = 1 := BundleIso.gaugeOf_self fun v => by
      change rd _ q₀ ((J p₀).J q₀ (rdInv _ q₀ (rd _ q₀ ((J p₀).J q₀ (rdInv _ q₀ v))))) = -v
      have h5 : ∀ w, (J p₀).J q₀ ((J p₀).J q₀ w) = -w := fun w =>
        congrArg (fun L : E →L[ℝ] E => L w) ((J p₀).sq q₀)
      rw [rdInv_rd hψ hq, h5, map_neg, rd_rdInv hψ hq]
    have h6 : ∀ᶠ L in 𝓝 (BundleIso.gaugeOf (R p₀ q₀) (R p₀ q₀)), IsUnit L := by
      rw [h4]; exact Units.isOpen.mem_nhds isUnit_one
    filter_upwards [h3.eventually h6, hsrc] with z hz hz'
    refine isUnit_of_homRead (S := Q) (f := id) (g := id) (x := z.2)
      (T := fun q => BundleIso.gaugeOf ((J p₀).J q) ((J z.1).J q)) hψ hψ hz' hz' ?_
    rw [BundleIso.homRead_gaugeOf (S := Q) (f := id) (J := (J p₀).J) (J' := (J z.1).J) (x := z.2) hψ hz']
    exact hz
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun p q => IsUnit (BundleIso.gaugeOf ((J p₀).J q) ((J p).J q))) key] with p hp q
    using hp q (mem_univ q)

/-- **Homotopy invariance of the index.**  Let `(u_p, J_p)` be a continuous family of smooth maps
`u_p : S → Q`, matched at the nodal pairs, and of almost complex structures, parametrized by a
preconnected space, and let `D_p` be operators of Cauchy–Riemann type along `(u_p, J_p)`.  Then the
index of `D_p` is the same for all `p`, for arbitrary atlases and arbitrary zeroth-order terms. -/
theorem CROperator.index_eq_of_homotopy [CompactSpace Q] [T2Space Q] {P : Type} [TopologicalSpace P]
    [PreconnectedSpace P] {U : P → X.S → Q} (hU : Continuous fun z : P × X.S => U z.1 z.2)
    {J : P → AlmostComplexStructure E Q} (hJ : IsContinuousFamily J) {δ : ℕ → ℝ}
    {A : ∀ p, HolAtlas (E := E) X (U p)} (h : ∀ p, IsCentre (A p) δ)
    (D : ∀ p, CROperator (ComplexAlong.of (J p) (h p).smooth)) (p p' : P) :
    (D p).index (h p) = (D p').index (h p') := by
  classical
  obtain ⟨g, -⟩ := exists_metric_isFlatOver (E := E) (Q := Q) ∅ (fun q => chartAt E q)
    (by simp) (by simp) (by simp) 1
  obtain ⟨L, -⟩ := exists_localAddition (E := E) (Q := Q) ∅ (fun q => chartAt E q)
    (by simp) (by simp) (by simp) g 1 1
  have key : IsLocallyConstant fun p => (D p).index (h p) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p₀
    obtain ⟨ρ, hρ⟩ := exists_expRadius_transport (L := L) (J := J p₀) g
    have h1 : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ (univ : Set X.S), (U p₀ y, U p y) ∈ ρ.pair.target := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      have hc : Continuous fun z : P × X.S => (U p₀ z.2, U z.1 z.2) :=
        (hU.comp (continuous_const.prodMk continuous_snd)).prodMk hU
      exact hc.continuousAt.eventually (ρ.pair.open_target.mem_nhds (ρ.diag_mem (U p₀ y)))
    filter_upwards [h1, hJ.eventually_isUnit p₀] with p hp hp'
    have Φ₁ := BundleIso.ofClose ρ (J p₀) hρ (h p₀).smooth (h p).smooth (h p₀).matching
      (h p).matching fun y => hp y (mem_univ y)
    have Φ₂ := BundleIso.ofStructures (ComplexAlong.of (J p₀) (h p).smooth)
      (ComplexAlong.of (J p) (h p).smooth) (h p).smooth (fun y => hp' (U p y)) fun x y hxy => by
        have := (h p).matching x y hxy
        constructor
        · change (J p₀).J (U p x) = (J p₀).J (U p y); rw [this]
        · change (J p).J (U p x) = (J p).J (U p y); rw [this]
    exact (BundleIso.index_eq (h p₀) (h p) (Φ₁.trans (h p).smooth.continuous Φ₂) (D p₀) (D p)).symm
  exact key.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ p) (mem_univ p')

end GWMemoir.General
