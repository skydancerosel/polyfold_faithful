import GWMemoir.General.FormsAlongMaps
import GWMemoir.General.ComplexTransport
import GWMemoir.General.ExponentialSection

/-!
# The bundle maps `Γ` on the `(0,1)`-forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, (3.9), p. 93, and the
bundle maps `Γ : u^*TQ → v^*TQ` on the forms, pp. 94–96.

Let `w : S → Q` be a map and `ζ` a section along `w`, both of class `(m, ρ)`, `m ≥ 3`, with values in the
domain of `exp`.  The maps `Γ[exp_w(ζ)(z), w(z)] : (T_{w(z)}Q, J) → (T_{exp_w(ζ)(z)}Q, J)` are complex
linear, and they are invertible if `ζ` takes values in the open neighbourhood `transportUnits` of the
zero section; it contains all vectors of length `< ε` for a suitable radius `ε`, if `Q` is closed.  Then
`ξ ↦ Γ ∘ ξ` is a linear bijection from the `(0,1)`-forms of class `(k, δ)` along `w` onto the
`(0,1)`-forms of class `(k, δ)` along `exp_w(ζ)`, for `2 ≤ k ≤ m` and all weights.  In a chart `ψ` in
which `exp` is affine the map `Γ` is `½ (1 - J_ψ(ψ q) J_ψ(ψ p))`.

## Main results

* `contMDiffAt_read`: smooth families of linear maps between tangent spaces, read in charts.
* **`isBundleMap_transport`**, **`isBundleMap_transport_inverse`**: `Γ`, `Γ⁻¹` along `w` are of class
  `m`.
* **`transportEquiv`**: the bijection `ξ ↦ Γ ∘ ξ` on every level.
* `transportForm_eq_pair`: the form `Γ[exp_w(ζ), w] ∘ ξ` with the two-point transport `Γ(q, p)`.
* **`rd_transportForm_of_affine`**: `Γ` in a chart in which `exp` is affine;
  `rd_transportForm_of_const`: if the structure is constant in the chart, it is the identity.
* **`exists_radius_transportUnits`**: `ζ` takes values in `transportUnits` if `|ζ|_g < ε`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Families of linear maps in charts -/

section Read

/-- `inTC` is the reading in the preferred charts. -/
lemma inTC_eq_rd {N : Type*} {f g : N → Q} {φ : N → E →L[ℝ] E} {n₀ n : N}
    (hf : f n ∈ (chartAt E (f n₀)).source) (hg : g n ∈ (chartAt E (g n₀)).source) :
    inTC f g φ n₀ n = (rd (chartAt E (g n₀)) (g n)).comp
      ((φ n).comp (rdInv (chartAt E (f n₀)) (f n))) := by
  rw [inTC, inTangentCoordinates_eq _ _ _ hf hg]
  have h1 : ∀ v, (tangentBundleCore 𝓘(ℝ, E) Q).coordChange (achart E (g n)) (achart E (g n₀))
      (g n) v = rd (chartAt E (g n₀)) (g n) v := fun v => tcc_eq_rd hg v
  have h2 : ∀ v, (tangentBundleCore 𝓘(ℝ, E) Q).coordChange (achart E (f n₀)) (achart E (f n))
      (f n) v = rdInv (chartAt E (f n₀)) (f n) v := fun v => by
    have h3 : ∀ a, (tangentBundleCore 𝓘(ℝ, E) Q).coordChange (achart E (f n)) (achart E (f n₀))
        (f n) a = rd (chartAt E (f n₀)) (f n) a := fun a => tcc_eq_rd hf a
    have h4 := (tangentBundleCore 𝓘(ℝ, E) Q).coordChange_comp (achart E (f n₀)) (achart E (f n))
      (achart E (f n₀)) (f n) ⟨⟨hf, mem_chart_source E (f n)⟩, hf⟩ v
    rw [(tangentBundleCore 𝓘(ℝ, E) Q).coordChange_self _ _ hf, h3] at h4
    have h5 := congrArg (rdInv (chartAt E (f n₀)) (f n)) h4
    rwa [rdInv_rd (chartAt_mem _) hf] at h5
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  rw [h2]
  exact h1 _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- **A smooth family of linear maps between tangent spaces is smooth in all charts.** -/
theorem contMDiffAt_read {f g : N → Q} {φ : N → E →L[ℝ] E} {n₀ : N}
    (hf : ContMDiffAt I 𝓘(ℝ, E) ∞ f n₀) (hg : ContMDiffAt I 𝓘(ℝ, E) ∞ g n₀)
    (h : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC f g φ n₀) n₀) {ψ ψ' : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hs : f n₀ ∈ ψ.source) (hs' : g n₀ ∈ ψ'.source) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun n => (rd ψ' (g n)).comp ((φ n).comp (rdInv ψ (f n)))) n₀ := by
  set e := chartAt E (f n₀)
  set e' := chartAt E (g n₀)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem _
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem _
  have h0 : f n₀ ∈ e.source := mem_chart_source E _
  have h0' : g n₀ ∈ e'.source := mem_chart_source E _
  have hc : ∀ {a : N → Q} {θ θ' : OpenPartialHomeomorph Q E}, ContMDiffAt I 𝓘(ℝ, E) ∞ a n₀ →
      θ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q → θ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q →
      a n₀ ∈ θ.source → a n₀ ∈ θ'.source →
      ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun n => chg θ θ' (θ (a n))) n₀ := by
    intro a θ θ' ha hθ hθ' h1 h2
    exact ContMDiffAt.comp (g := chg θ θ') n₀ (contDiffAt_chg hθ hθ' (θ.map_source h1)
      (by rwa [θ.left_inv h1])).contMDiffAt
      (ContMDiffAt.comp (g := θ) n₀ (contMDiffAt_of_mem_maximalAtlas hθ h1) ha)
  refine ((hc hg he' hψ' h0' hs').clm_comp (h.clm_comp (hc hf hψ he hs h0))).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds h0),
    hf.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hs),
    hg.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds h0'),
    hg.continuousAt.preimage_mem_nhds (ψ'.open_source.mem_nhds hs')] with n h1 h2 h3 h4
  ext v
  rw [inTC_eq_rd h1 h3]
  simp only [ContinuousLinearMap.comp_apply]
  obtain ⟨v, rfl⟩ : ∃ b, rd ψ (f n) b = v := ⟨rdInv ψ (f n) v, rd_rdInv hψ h2 v⟩
  rw [rdInv_rd hψ h2, ← rd_trans hψ he h2 h1, rdInv_rd he h1, ← rd_trans he' hψ' h3 h4]

end Read

/-! ## 2. The bundle maps `Γ` along a map -/

variable {n : ℕ} {X : NodalSurface n} {w : X.S → Q} {k m : ℕ} {δ : ℝ} {ζ : Section E X}

/-- The class of a smooth function of the vectors `ζ(z) ∈ T_{w(z)}Q`. -/
theorem ptClass_comp_vecAt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (hm : 3 ≤ m)
    (hw : MapClass (E := E) m 0 w) (hζ : SecClass m 0 w ζ) {F : TangentBundle 𝓘(ℝ, E) Q → V}
    {y : X.S} (hF : ∀ᶠ x in 𝓝 (vecAt w ζ y : TangentBundle 𝓘(ℝ, E) Q),
      ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, V) ∞ F x) :
    PtClass m 0 (fun z => F (vecAt w ζ z)) y := by
  set e := chartAt E (w y)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem _
  have hy : w y ∈ e.source := mem_chart_source E _
  set T := tangentChart e he
  have hTy : T.symm (e (w y), rd e (w y) (ζ y)) = vecAt w ζ y := T.left_inv (x := vecAt w ζ y) hy
  have ht : (e (w y), rd e (w y) (ζ y)) ∈ T.target := ⟨e.map_source hy, mem_univ _⟩
  have h1 : PtClass m 0 (fun z => (e (w z), rd e (w z) (ζ z))) y :=
    (hw.read hm he hy).pair (hζ.read hm hw he hy)
  refine (h1.comp hm (T := fun p => F (T.symm p)) ?_).congr ?_
  · filter_upwards [T.open_target.mem_nhds ht, (T.continuousAt_symm ht).eventually
      (by rw [hTy]; exact hF)] with p hp hp'
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := F) p hp'
      ((contMDiffOn_tangentChart_symm he).contMDiffAt (T.open_target.mem_nhds hp)))
  · filter_upwards [eventually_source hw.continuous hy] with z hz
    exact congrArg F (T.left_inv (x := vecAt w ζ z) hz)

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)

/-- The family `z ↦ Γ[exp_w(ζ)(z), w(z)]`. -/
def transportAlong (w : X.S → Q) (ζ : Section E X) (z : X.S) : E →L[ℝ] E :=
  L.transport J (w z) (ζ z)

variable {J L}

/-- **The maps `Γ[exp_w(ζ), w]` are of class `m`.** -/
theorem isBundleMap_transport (hm : 3 ≤ m) (hw : MapClass (E := E) m 0 w) (hζ : SecClass m 0 w ζ)
    (hO : InDomain L w ζ) : IsBundleMap m w (expMap L w ζ) (transportAlong J L w ζ) := fun y => by
  refine ⟨_, chartAt_mem (w y), _, chartAt_mem (expMap L w ζ y), mem_chart_source E _,
    mem_chart_source E _, ptClass_comp_vecAt hm hw hζ (F := fun x : TangentBundle 𝓘(ℝ, E) Q =>
      (rd (chartAt E (expMap L w ζ y)) (L.ex x)).comp ((L.transport J x.proj x.2).comp
        (rdInv (chartAt E (w y)) x.proj))) ?_⟩
  have h1 := (contMDiffAt_ex_of_mem L (hO y)).continuousAt.eventually_mem
    ((chartAt E (expMap L w ζ y)).open_source.mem_nhds (mem_chart_source E _))
  have h2 := (continuous_proj'.continuousAt (x := (vecAt w ζ y : TangentBundle 𝓘(ℝ, E) Q))
    ).eventually_mem ((chartAt E (w y)).open_source.mem_nhds (mem_chart_source E _))
  filter_upwards [h1, h2, L.isOpen.mem_nhds (hO y)] with x h1 h2 h3
  exact contMDiffAt_read (f := fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (g := L.ex)
    (φ := fun x => L.transport J x.proj x.2) contMDiff_proj.contMDiffAt (contMDiffAt_ex_of_mem L h3)
    (contMDiffAt_transport L J h3) (chartAt_mem _) (chartAt_mem _) h2 h1

/-- **The inverse maps are of class `m`**, where `Γ` is invertible. -/
theorem isBundleMap_transport_inverse (hm : 3 ≤ m) (hw : MapClass (E := E) m 0 w)
    (hζ : SecClass m 0 w ζ) (hU : ∀ z, vecAt w ζ z ∈ transportUnits L J) :
    IsBundleMap m (expMap L w ζ) w fun z => Ring.inverse (transportAlong J L w ζ z) := fun y => by
  have hO : InDomain L w ζ := fun z => (hU z).1
  refine ⟨_, chartAt_mem (expMap L w ζ y), _, chartAt_mem (w y), mem_chart_source E _,
    mem_chart_source E _, ptClass_comp_vecAt hm hw hζ (F := fun x : TangentBundle 𝓘(ℝ, E) Q =>
      (rd (chartAt E (w y)) x.proj).comp ((Ring.inverse (L.transport J x.proj x.2)).comp
        (rdInv (chartAt E (expMap L w ζ y)) (L.ex x)))) ?_⟩
  have h1 := (contMDiffAt_ex_of_mem L (hO y)).continuousAt.eventually_mem
    ((chartAt E (expMap L w ζ y)).open_source.mem_nhds (mem_chart_source E _))
  have h2 := (continuous_proj'.continuousAt (x := (vecAt w ζ y : TangentBundle 𝓘(ℝ, E) Q))
    ).eventually_mem ((chartAt E (w y)).open_source.mem_nhds (mem_chart_source E _))
  filter_upwards [h1, h2, (isOpen_transportUnits L J).mem_nhds (hU y)] with x h1 h2 h3
  exact contMDiffAt_read (f := L.ex) (g := fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj)
    (φ := fun x => Ring.inverse (L.transport J x.proj x.2)) (contMDiffAt_ex_of_mem L h3.1)
    contMDiff_proj.contMDiffAt (contMDiffAt_transport_inverse L J h3) (chartAt_mem _)
    (chartAt_mem _) h1 h2

lemma transportAlong_comp_J (z : X.S) (v : E) :
    transportAlong J L w ζ z (J.J (w z) v) =
      J.J (expMap L w ζ z) (transportAlong J L w ζ z v) :=
  congrArg (fun T : E →L[ℝ] E => T v) (L.transport_comp_J J (w z) (ζ z))

/-- **The form `Γ[exp_w(ζ), w] ∘ ξ`** along `exp_w(ζ)`. -/
def transportForm (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (w : X.S → Q)
    (ζ : Section E X) : Form E X →ₗ[ℝ] Form E X := compForm (transportAlong J L w ζ)

lemma transportForm_apply (ξ : Form E X) (z : X.S) (v : E2) :
    transportForm J L w ζ ξ z v = L.transport J (w z) (ζ z) (ξ z v) := rfl

lemma transportForm_zero (ξ : Form E X) : transportForm J L w 0 ξ = ξ := by
  funext z; ext v
  have h : L.transport J (w z) 0 = ContinuousLinearMap.id ℝ E := L.transport_zero J (w z)
  exact congrArg (fun T : E →L[ℝ] E => T (ξ z v)) h

variable (J) in
/-- The structure `J ∘ exp_w(ζ)`. -/
theorem isComplexAlong_expMap (hm : 3 ≤ m) (hw : MapClass (E := E) m 0 w) (hζ : SecClass m 0 w ζ)
    (hO : InDomain L w ζ) : IsComplexAlong m (expMap L w ζ) fun z => J.J (expMap L w ζ z) :=
  .of J hm (mapClass_expMap hm hw hζ hO)

/-- **The maps `Γ` on the forms**: for `2 ≤ k ≤ m` and every weight `δ`, `ξ ↦ Γ[exp_w(ζ), w] ∘ ξ` is a
linear bijection from the `(0,1)`-forms of class `(k, δ)` along `w` onto the `(0,1)`-forms of class
`(k, δ)` along `exp_w(ζ)`. -/
def transportEquiv (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ)
    (hw : MapClass (E := E) m 0 w) (hζ : SecClass m 0 w ζ)
    (hU : ∀ z, vecAt w ζ z ∈ transportUnits L J) :
    formsAlong (.of J hm hw) hk hkm hδ ≃ₗ[ℝ]
      formsAlong (isComplexAlong_expMap J hm hw hζ fun z => (hU z).1) hk hkm hδ :=
  bundleMapEquiv _ _ hk hkm hδ (isBundleMap_transport hm hw hζ fun z => (hU z).1)
    (isBundleMap_transport_inverse hm hw hζ hU) transportAlong_comp_J
    (fun z v => congrArg (fun T : E →L[ℝ] E => T v) (Ring.inverse_mul_cancel _ (hU z).2))
    (fun z v => congrArg (fun T : E →L[ℝ] E => T v) (Ring.mul_inverse_cancel _ (hU z).2))

lemma transportEquiv_apply (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ)
    (hw : MapClass (E := E) m 0 w) (hζ : SecClass m 0 w ζ)
    (hU : ∀ z, vecAt w ζ z ∈ transportUnits L J) (ξ : formsAlong (.of J hm hw) hk hkm hδ) :
    (transportEquiv hm hk hkm hδ hw hζ hU ξ).1 = transportForm J L w ζ ξ.1 := rfl

/-! ## 3. The two-point form and the size of `ζ` -/

/-- `Γ[exp_w(ζ)(z), w(z)]` is the two-point transport `Γ(q, p)`, for short `ζ`. -/
theorem transportForm_eq_pair {g : RiemMetric E Q} (ρ : ExpRadius L g)
    (h : ∀ z, metricNorm g (vecAt w ζ z) < ρ.ε) (ξ : Form E X) (z : X.S) :
    transportForm J L w ζ ξ z = (pairTransport ρ J (w z, expMap L w ζ z)).comp (ξ z) := by
  have h1 := pairTransport_ex ρ J (h z)
  ext v
  exact (congrArg (fun T : E →L[ℝ] E => T (ξ z v)) h1).symm

variable (J L) in
/-- **For a closed manifold `Q` there is `ε > 0`** such that the maps `Γ` are invertible along all `ζ`
with `|ζ(z)|_g < ε`. -/
theorem exists_radius_transportUnits [CompactSpace Q] [T2Space Q] (g : RiemMetric E Q) :
    ∃ ρ : ExpRadius L g, ∀ x : TangentBundle 𝓘(ℝ, E) Q, metricNorm g x < ρ.ε →
      x ∈ transportUnits L J :=
  let ⟨ρ, h⟩ := exists_expRadius_transport (L := L) (J := J) g
  ⟨ρ, fun x hx => ⟨ρ.subset x hx, h x hx⟩⟩

/-! ## 4. `Γ` in a chart in which `exp` is affine -/

section Chart

variable {ψ : OpenPartialHomeomorph Q E}

/-- **`Γ` in the chart**: where `exp` is affine in the chart `ψ` onto `E`, the reading of `Γ ∘ ξ` in `ψ`
is the reading of `ξ`, multiplied by `½ (1 - J_ψ(ψ q) J_ψ(ψ p))`, `p = w(z)`, `q = exp_w(ζ)(z)`. -/
theorem rd_transportForm_of_affine (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (honto : ψ.target = univ) (hL : L.IsAffineIn ψ) {z : X.S} (hz : w z ∈ ψ.source)
    (h1 : ‖ψ (w z)‖ < 2) (h2 : ‖rd ψ (w z) (ζ z)‖ < 2) (ξ : Form E X) (v : E2) :
    rd ψ (expMap L w ζ z) (transportForm J L w ζ ξ z v) =
      gammaFlat (chartStructure J ψ hψ honto) (ψ (w z) + rd ψ (w z) (ζ z)) (ψ (w z))
        (rd ψ (w z) (ξ z v)) := by
  have h3 := transport_in_chart J L hψ honto hz (v := (ζ z : E)) (eventually_eq_chartAdd L hL hz h1 h2)
  have h4 : ψ (L.ex ⟨w z, ζ z⟩) = ψ (w z) + rd ψ (w z) (ζ z) := (ex_of_isAffineIn hL hz h1 h2.le).2
  rw [h4] at h3
  rw [← h3]
  exact congrArg (fun b => rd ψ (L.ex ⟨w z, ζ z⟩) (L.transport J (w z) (ζ z) b))
    (rdInv_rd hψ hz (ξ z v)).symm

/-- If `J` is constant in the chart, then the readings of `Γ ∘ ξ` and `ξ` are equal. -/
theorem rd_transportForm_of_const (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (honto : ψ.target = univ) (hL : L.IsAffineIn ψ) {z : X.S} (hz : w z ∈ ψ.source)
    (h1 : ‖ψ (w z)‖ < 2) (h2 : ‖rd ψ (w z) (ζ z)‖ < 2)
    (hJ : readJ J ψ (ψ (expMap L w ζ z)) = readJ J ψ (ψ (w z))) (ξ : Form E X) (v : E2) :
    rd ψ (expMap L w ζ z) (transportForm J L w ζ ξ z v) = rd ψ (w z) (ξ z v) :=
  congrArg (fun T : E →L[ℝ] E => T (ξ z v)) (dchart_transport_of_readJ_eq J L hψ honto hz
    (eventually_eq_chartAdd L hL hz h1 h2) hJ)

end Chart

end GWMemoir.General
