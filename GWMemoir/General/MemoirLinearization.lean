import GWMemoir.General.OrientationTransitionDerivative
import GWMemoir.General.OrientationTangentSlices
import GWMemoir.General.OrientationLinearized
import GWMemoir.General.LinearCRHomotopy
import GWMemoir.General.NearbySections

/-!
# The linearization at a smooth point as an operator along `w = exp_u(η₀)`: (5.90) and (5.91)

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Appendix 5.11: (5.88)–(5.91) and Proposition 5.67.

Let `D` be good data at a stable map `α` with the map `u` on a surface without nodes, `q = (v, η₀)` a smooth point of the
domain of the filled section `f̂`, which is here the Cauchy–Riemann section, and `w = exp_u(η₀) : (S, j(v)) → Q`.  With

* `Θ_q(ξ) = Γ(w, u) ∘ ξ ∘ δ(v)`, from the forms along `u` over `(S, j)` to the forms along `w` over `(S, j(v))`,
* `Φ~_q(v˙, η˙) = (v˙, D₂exp(η₀) η˙)`, from the tangent space at `q` to pairs of a deformation and a section along `w`,
* `L_q(v˙, ζ) = D_w ζ + A(v˙)`, where `D_w` is the linearized Cauchy–Riemann operator `linearizedCR` along `w` over `(S, j(v))`,

the identity (5.91) is `Θ_q ∘ D f̂(q) = L_q ∘ Φ~_q + K ∘ D₂exp(η₀)`, where `K` is an operator of order zero,
`(K ζ)(y) = B(y) ζ(y)`, and an sc⁺-operator.  In the memoir the terms of order zero are a part of `L_q`, and the section `f` is
replaced by `f - s` with an sc⁺-section `s`, which also changes the derivative by an sc⁺-operator.  So `D f̂(q)` and
`Θ_q⁻¹ ∘ L_q ∘ Φ~_q` differ by a compact operator.

The surface `(S, j(v))` is `GoodData.domAt`, the map `w` is `GoodData.mapOf`.  The statements hold for every atlas along `w`
(`IsCentre A' δ`); there is one by `GoodData.exists_isCentre_mapOf`.

## Main results

* `CROperator.exists_zerothOrder`: two operators of Cauchy–Riemann type for one complex structure differ by an operator of order zero;
* `transportIso`, `fibreIso`: `Γ(w, u)` and `D₂exp(η₀)` as isomorphisms of complex bundles;
* `GoodData.fibreOp`, `GoodData.thetaOp`: `D₂exp(η₀)` and `Θ_q` as sc-operators with inverses;
  `GoodData.mem_range_fibreOp_incE`: the sections along `w` with the constraints `D₂exp(η₀) H`;
* `GoodData.paramForm`, **`GoodData.transport_formOf_scDeriv_defInc`**: the term `A(v˙)` of (5.90);
* `GoodData.linearizedAt`, `GoodData.tangentChange`: the maps `L_q` and `Φ~_q`;
* **`GoodData.exists_scPlus_linearization`**, **`GoodData.exists_scPlus_thetaOp_comp`**: (5.90) and (5.91);
* **`GoodData.isCompactOperator_scDeriv_sub`**, `GoodData.isCompactOperator_scDeriv_sub_linearizedCR`: the comparison modulo
  compact operators.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Operators with one complex structure differ by a term of order zero -/

section Zeroth

open HolAtlas

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}

/-- **Two operators of Cauchy–Riemann type for one complex structure differ by an operator of order zero**: the
value of the difference at a point `y` depends only on `η(y)`. -/
theorem CROperator.exists_zerothOrder (D D' : CROperator JJ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    ∃ B : X.S → E →L[ℝ] (E2 →L[ℝ] E), ∀ (δ : ℝ), 0 ≤ δ → δ < 2 * π → ∀ η : Section E X, SecClass 3 δ u η →
      ∀ y, D.toFun η y = D'.toFun η y + B y (η y) := by
  classical
  have key : ∀ y, ∃ B : E →L[ℝ] (E2 →L[ℝ] E), ∀ (δ : ℝ), 0 ≤ δ → δ < 2 * π → ∀ η : Section E X, SecClass 3 δ u η →
      D.toFun η y = D'.toFun η y + B (η y) := fun y => by
    by_cases hyn : y ∈ nodalPts X
    · refine ⟨0, fun δ _ _ η _ => ?_⟩
      rw [D.node _ y hyn, D'.node _ y hyn, zero_apply, add_zero]
    obtain ⟨a, hy, -⟩ := exists_patch (E := E) hu.continuous y univ_mem
    obtain ⟨N, -, -, hN⟩ := D.formFun_eq hu.continuous a
    obtain ⟨N', -, -, hN'⟩ := D'.formFun_eq hu.continuous a
    let R : E →L[ℝ] (E2 →L[ℝ] E) := (reconL a.κ y (-2 * π * a.κ y) (JJ.J y)).comp (rdInv a.ψ (u y))
    refine ⟨R.comp ((N y - N' y).comp (rd a.ψ (u y))), fun δ h0 h1 η hη => ?_⟩
    have hd := CROperator.diffAt_secRead hu h0 h1 hη hy hyn
    have hrec : ∀ C : CROperator JJ, C.toFun η y = R (a.formFun (C.toFun η) y) := fun C => by
      refine (recon_eq (JJ := JJ) a.hol hy (Patch.factor_ne hy hyn) (C.anti η y hyn)).symm.trans ?_
      change _ = reconL a.κ y (-2 * π * a.κ y) (JJ.J y) (rdInv a.ψ (u y) (rd a.ψ (u y) _))
      rw [rdInv_rd a.mem (a.image y hy)]; rfl
    rw [hrec D, hrec D', hN η y hy hyn hd, hN' η y hy hyn hd]
    change _ = _ + R ((N y - N' y) (rd a.ψ (u y) (η y)))
    rw [← _root_.map_add]
    refine congrArg R ?_
    change _ = _ + (N y (secRead u a.ψ η y) - N' y (secRead u a.ψ η y))
    abel
  choose B hB using key
  exact ⟨B, fun δ h0 h1 η hη y => hB y δ h0 h1 η hη⟩

end Zeroth

/-! ## 2. The bundle maps along `w = exp_u(k)` -/

section BundleMaps

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {k : Section E X}

/-- `y ↦ (u(y), k(y))` is smooth. -/
private lemma contMDiff_vecAt (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hk : IsSmoothSection u k) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E).tangent ∞ (vecAt u k) := fun y => by
  set ψ := chartAt E (u y)
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := HolAtlas.chartAt_mem (u y)
  have hy : u y ∈ ψ.source := mem_chart_source E (u y)
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E × E) ∞ (fun z => (ψ (u z), HolAtlas.rd ψ (u z) (k z))) y :=
    (ContMDiffAt.comp (g := ψ) y (contMDiffAt_of_mem_maximalAtlas hψ hy)
      hu.contMDiffAt).prodMk_space (hk.read hu hψ hy)
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E).tangent ∞ (fun z => vecOf ψ (ψ (u z), HolAtlas.rd ψ (u z) (k z))) y :=
    ContMDiffAt.comp (g := vecOf ψ) y ((contMDiffOn_vecOf hψ).contMDiffAt
      ((ψ.open_target.prod isOpen_univ).mem_nhds ⟨ψ.map_source hy, mem_univ _⟩)) h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hy)] with z hz
  rw [vecOf_read hψ hz]

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hk : IsCoreSection J L u k)

include hu hk in
/-- The map `w = exp_u(k)` is smooth. -/
theorem IsCoreSection.contMDiff_expMap : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap L u k) :=
  General.contMDiff_expMap hu hk.smooth fun y => (hk.units y).1

/-- **The transport `Γ(exp_u(k), u)`** as an isomorphism `(u^*TQ, J(u)) → (w^*TQ, J(w))`, `w = exp_u(k)`. -/
def transportIso (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap L u k)) :
    BundleIso (ComplexAlong.of J hu) (ComplexAlong.of J hw) :=
  BundleIso.ofUnits hu hw (fun y => L.transport J (u y) (k y)) (fun y => (hk.units y).2)
    (fun y v => congrArg (fun T : E →L[ℝ] E => T v) (L.transport_comp_J J (u y) (k y)))
    (fun y => by
      have h1 := (contMDiffAt_transport L J (hk.units y).1).comp y (contMDiff_vecAt hu hk.smooth y)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_source hu.continuous (mem_chart_source E (u y)),
        eventually_source hw.continuous (mem_chart_source E (expMap L u k y))] with z hz hz'
      exact (inTC_eq_homRead (S := TangentBundle 𝓘(ℝ, E) Q) (f := fun x => x.proj) (g := L.ex)
        (T := fun x => L.transport J x.proj x.2) (x₀ := vecAt u k y) (x := vecAt u k z) hz hz').symm)
    fun x y h => by
      have h1 : ∀ z ∈ nodalPts X, (L.transport J (u z) (k z) : E →L[ℝ] E) = 1 := fun z hz => by
        rw [hk.node z hz]; exact L.transport_zero J (u z)
      rw [h1 x ⟨_, h, Sym2.mem_mk_left _ _⟩, h1 y ⟨_, h, Sym2.mem_mk_right _ _⟩]

/-- **The derivative `D₂exp(k)` along the fibres** as an isomorphism `(u^*TQ, M⁻¹ J M) → (w^*TQ, J(w))`. -/
def fibreIso (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap L u k)) :
    BundleIso ((ComplexAlong.of J hu).conj (hk.isAutField hu) hu) (ComplexAlong.of J hw) :=
  (ComplexAlong.conjIso (ComplexAlong.of J hu) (hk.isAutField hu) hu hk.matching).trans hu.continuous
    (transportIso hu hk hw)

lemma transportIso_T (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap L u k)) (y : X.S) (v : E) :
    (transportIso (J := J) hu hk hw).T y v = L.transport J (u y) (k y) v := rfl

lemma fibreIso_T (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap L u k)) (y : X.S) (v : E) :
    (fibreIso (J := J) hu hk hw).T y v = L.dex (u y) (k y) v :=
  congrArg (fun T : E →L[ℝ] E => T (L.dex (u y) (k y) v)) (Ring.mul_inverse_cancel _ (hk.units y).2)

/-- **The operator along `u` and the linearized operator along `w = exp_u(k)`**: with the operator `C = M⁻¹ ∘ D` of
`frozenCR`, `Γ ∘ D η = D₂exp ∘ C η`. -/
theorem transport_crDer (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap L u k)) (η : Section E X) (y : X.S) :
    (L.transport J (u y) (k y) : E →L[ℝ] E).comp (crDer u J L X.j k η y) =
      (fibreIso hu hk hw).mapForm ((frozenCR hu hk).toFun η) y :=
  ContinuousLinearMap.ext fun v => by
    change L.transport J (u y) (k y) _ = L.transport J (u y) (k y) (gaugeMat u J L k y
      (Ring.inverse (gaugeMat u J L k y) (crDer u J L X.j k η y v)))
    exact congrArg (L.transport J (u y) (k y) : E →L[ℝ] E)
      (congrArg (fun T : E →L[ℝ] E => T (crDer u J L X.j k η y v))
        (Ring.mul_inverse_cancel _ ((hk.isAutField hu).unit y))).symm

end BundleMaps

/-! ## 3. The map `w = exp_u(η₀)`, its constraints and the bundle maps `D₂exp(η₀)` and `Θ` -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)
  {J : AlmostComplexStructure E Q} [IsEmpty α.dom.nodes] (hU : D.IsShort J) (hR : D.IsWithinExpRadius)
  {p : D.ParSp 0} (hp : p ∈ D.fillDom) (hs : p ∈ D.ParSp.smooth)

/-- **The surface `(S, j(v))`** of the point `p = (v, η₀)`. -/
abbrev domAt (p : D.ParSp 0) : NodalSurface m := withJ α.dom (D.strAt p)

include hU hR hp hs in
/-- The map `w = exp_u(η₀)` is smooth. -/
theorem contMDiff_mapOf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (D.mapOf p) :=
  (D.isCoreSection_secOf hU hR hp hs).contMDiff_expMap D.centre.smooth

include hU hR hp hs in
/-- **The data of the linear theory along `w`** over the surface `(S, j(v))`. -/
theorem exists_isCentre_mapOf : ∃ A' : HolAtlas (E := E) (X := D.domAt p) (D.mapOf p), IsCentre A' δ := by
  have hw := D.contMDiff_mapOf hU hR hp hs
  have hm : ∀ x y, s(x, y) ∈ (D.domAt p).nodes → D.mapOf p x = D.mapOf p y := fun x y h =>
    (IsEmpty.false (α := α.dom.nodes) ⟨_, h⟩).elim
  obtain ⟨A', hA', -⟩ := HolAtlas.exists_separated (X := D.domAt p) (E := E) hw.continuous hm
    (fun _ => univ) fun _ => univ_mem
  exact ⟨A', hw, hm, hA', D.centre.pos, D.centre.mono, D.centre.lt⟩

variable {A' : HolAtlas (E := E) (X := D.domAt p) (D.mapOf p)} (h' : IsCentre A' δ)

/-- **The complex structure `J(w)`** of `w^*TQ` over `(S, j(v))`. -/
abbrev complexAt (J : AlmostComplexStructure E Q) (h' : IsCentre A' δ) : ComplexAlong (E := E) (X := D.domAt p) (D.mapOf p) :=
  ComplexAlong.of (X := D.domAt p) J h'.smooth

omit [IsEmpty α.dom.nodes] in
/-- The section `η₀` over `(S, j(v))`. -/
private lemma coreSection_domAt (h : IsCoreSection J D.L α.u (D.secOf p)) :
    IsCoreSection (X := D.domAt p) J D.L α.u (D.secOf p) := ⟨h.smooth, h.units, h.dex, h.node⟩

/-- `D₂exp(η₀) : (u^*TQ, M⁻¹ J M) → (w^*TQ, J(w))` over `(S, j(v))`. -/
private def fibreAt : BundleIso (X := D.domAt p)
    ((ComplexAlong.of (X := D.domAt p) J D.centre.smooth).conj
      ((D.coreSection_domAt (D.isCoreSection_secOf hU hR hp hs)).isAutField D.centre.smooth) D.centre.smooth)
    (D.complexAt J h') :=
  fibreIso (X := D.domAt p) D.centre.smooth (D.coreSection_domAt (D.isCoreSection_secOf hU hR hp hs)) h'.smooth

/-- `Γ(exp_u(η₀), u) : (u^*TQ, J(u)) → (w^*TQ, J(w))` over `(S, j(v))`. -/
private def gammaAt : BundleIso (X := D.domAt p) (ComplexAlong.of (X := D.domAt p) J D.centre.smooth) (D.complexAt J h') :=
  transportIso (X := D.domAt p) D.centre.smooth (D.coreSection_domAt (D.isCoreSection_secOf hU hR hp hs)) h'.smooth

private lemma near_nodes (x : α.dom.S) (hx : x ∈ nodalPts α.dom) :
    ∀ᶠ z in 𝓝 x, (D.strAt p).J z = α.dom.j.J z := (notMem_nodalPts_of_isEmpty x hx).elim

include hU hR hp hs in
private theorem exists_fibreOp : ∃ (T : ScOperator D.centre.sections h'.sections) (T' : ScOperator h'.sections D.centre.sections),
    (∀ v y, (h'.sec (T 0 v) y : E) = D.L.dex (α.u y) (D.secOf p y) (D.centre.sec v y)) ∧
      (∀ v, T' 0 (T 0 v) = v) ∧ ∀ v, T 0 (T' 0 v) = v := by
  obtain ⟨A₁, h₁⟩ := D.centre.exists_withJ (D.strAt p)
  obtain ⟨S, S', hS, hS', hSS, hSS'⟩ := D.centre.exists_sectionsJ h₁ D.near_nodes
  let Φ := D.fibreAt hU hR hp hs h'
  obtain ⟨T, hT⟩ := Φ.exists_opSec h₁ h'
  obtain ⟨T', hT'⟩ := Φ.symm.exists_opSec h' h₁
  have hTT : ∀ v, T' 0 (T 0 v) = v := fun v => h₁.sec_injective (by rw [hT', hT]; exact Φ.mapSec_symm _)
  have hTT' : ∀ v, T 0 (T' 0 v) = v := fun v => h'.sec_injective (by rw [hT, hT']; exact Φ.symm.mapSec_symm _)
  refine ⟨T.comp S, S'.comp T', fun v y => ?_, fun v => ?_, fun v => ?_⟩
  · refine (congrFun (hT (S 0 v)) y).trans ?_
    refine (fibreIso_T (X := D.domAt p) D.centre.smooth
      (D.coreSection_domAt (D.isCoreSection_secOf hU hR hp hs)) h'.smooth y (h₁.sec (S 0 v) y)).trans ?_
    exact congrArg (D.L.dex (α.u y) (D.secOf p y)) (congrFun (hS v) y)
  · exact (congrArg (S' 0) (hTT _)).trans (hSS v)
  · exact (congrArg (T 0) (hSS' _)).trans (hTT' v)

/-- **The isomorphism `Φ : η ↦ D₂exp(η₀) η`** from the sections along `u` to the sections along `w = exp_u(η₀)`, on
every level. -/
def fibreOp : ScOperator D.centre.sections h'.sections := (D.exists_fibreOp hU hR hp hs h').choose

/-- The inverse of `fibreOp`. -/
def fibreOpInv : ScOperator h'.sections D.centre.sections := (D.exists_fibreOp hU hR hp hs h').choose_spec.choose

lemma sec_fibreOp (v : D.centre.sections 0) (y : α.dom.S) :
    (h'.sec (D.fibreOp hU hR hp hs h' 0 v) y : E) = D.L.dex (α.u y) (D.secOf p y) (D.centre.sec v y) :=
  (D.exists_fibreOp hU hR hp hs h').choose_spec.choose_spec.1 v y

lemma fibreOpInv_fibreOp (v) : D.fibreOpInv hU hR hp hs h' 0 (D.fibreOp hU hR hp hs h' 0 v) = v :=
  (D.exists_fibreOp hU hR hp hs h').choose_spec.choose_spec.2.1 v

lemma fibreOp_fibreOpInv (v) : D.fibreOp hU hR hp hs h' 0 (D.fibreOpInv hU hR hp hs h' 0 v) = v :=
  (D.exists_fibreOp hU hR hp hs h').choose_spec.choose_spec.2.2 v

/-- **The space `H³_H(w^*TQ)`**: the image of `E_u` under `D₂exp(η₀)` consists of the sections `ζ` along `w` with
`ζ(z) ∈ D₂exp(η₀(z)) H_{u(z)}` for `z ∈ Σ`. -/
theorem mem_range_fibreOp_incE {ζ : h'.sections 0} :
    (∃ η : D.Eu 0, D.fibreOp hU hR hp hs h' 0 (D.incE η) = ζ) ↔
      ∀ z ∈ D.stabSet, ∃ a ∈ D.T.tangent (α.u z) (α.u z), D.L.dex (α.u z) (D.secOf p z) a = (h'.sec ζ z : E) := by
  constructor
  · rintro ⟨η, rfl⟩ z hz
    exact ⟨_, D.sec_mem_tangent η hz, (D.sec_fibreOp hU hR hp hs h' _ z).symm⟩
  · intro h
    obtain ⟨η, hη⟩ := D.exists_sec_eq (v := D.fibreOpInv hU hR hp hs h' 0 ζ) fun z hz => by
      obtain ⟨a, ha, e⟩ := h z hz
      have h1 := D.sec_fibreOp hU hR hp hs h' (D.fibreOpInv hU hR hp hs h' 0 ζ) z
      rw [fibreOp_fibreOpInv, ← e] at h1
      have h2 := (D.isCoreSection_secOf hU hR hp hs).dex z
      have h3 : ∀ b, Ring.inverse (D.L.dex (α.u z) (D.secOf p z)) (D.L.dex (α.u z) (D.secOf p z) b) = b := fun b =>
        congrArg (fun T : E →L[ℝ] E => T b) (Ring.inverse_mul_cancel _ h2)
      have h4 := congrArg (fun b => Ring.inverse (D.L.dex (α.u z) (D.secOf p z)) b) h1
      simp only [h3] at h4
      rw [← h4]; exact ha
    exact ⟨η, by rw [hη, fibreOp_fibreOpInv]⟩

include hU hR hp hs in
private theorem exists_thetaOp : ∃ (R : ScOperator (D.Fu J) (h'.forms (D.complexAt J h')))
    (R' : ScOperator (h'.forms (D.complexAt J h')) (D.Fu J)),
    (∀ ξ y, h'.form (D.complexAt J h') (R 0 ξ) y =
      ((D.L.transport J (α.u y) (D.secOf p y) : E →L[ℝ] E).comp (D.formOf J ξ y)).comp (deltaMap α.dom (D.strAt p) y)) ∧
      (∀ ξ, R' 0 (R 0 ξ) = ξ) ∧ ∀ ξ, R 0 (R' 0 ξ) = ξ := by
  obtain ⟨A₁, h₁⟩ := D.centre.exists_withJ (D.strAt p)
  obtain ⟨S, S', hS, hSS, hSS'⟩ := D.centre.exists_formsJ (JJ := D.JJ J) h₁ D.near_nodes
    (D.isUnit_deltaMap (D.v_mem_of_fillDom hp))
  let Φ := D.gammaAt hU hR hp hs h'
  obtain ⟨T, hT⟩ := Φ.exists_opForm h₁ h'
  obtain ⟨T', hT'⟩ := Φ.symm.exists_opForm h' h₁
  have hTT : ∀ v, T' 0 (T 0 v) = v := fun v => h₁.form_injective (by rw [hT', hT]; exact Φ.mapForm_symm _)
  have hTT' : ∀ v, T 0 (T' 0 v) = v := fun v => h'.form_injective (by rw [hT, hT']; exact Φ.symm.mapForm_symm _)
  refine ⟨T.comp S, S'.comp T', fun ξ y => ?_, fun v => ?_, fun v => ?_⟩
  · refine (congrFun (hT (S 0 ξ)) y).trans ?_
    exact congrArg (fun B : E2 →L[ℝ] E => (D.L.transport J (α.u y) (D.secOf p y) : E →L[ℝ] E).comp B) (congrFun (hS ξ) y)
  · exact (congrArg (S' 0) (hTT _)).trans (hSS v)
  · exact (congrArg (T 0) (hSS' _)).trans (hTT' v)

/-- **The isomorphism `Θ : ξ ↦ Γ(exp_u(η₀), u) ∘ ξ ∘ δ(v)`** from the forms along `u` over `(S, j)` to the forms along
`w = exp_u(η₀)` over `(S, j(v))`, on every level. -/
def thetaOp : ScOperator (D.Fu J) (h'.forms (D.complexAt J h')) := (D.exists_thetaOp hU hR hp hs h').choose

/-- The inverse `Θ⁻¹`. -/
def thetaOpInv : ScOperator (h'.forms (D.complexAt J h')) (D.Fu J) :=
  (D.exists_thetaOp hU hR hp hs h').choose_spec.choose

lemma form_thetaOp (ξ : D.Fu J 0) (y : α.dom.S) : h'.form (D.complexAt J h') (D.thetaOp hU hR hp hs h' 0 ξ) y =
    ((D.L.transport J (α.u y) (D.secOf p y) : E →L[ℝ] E).comp (D.formOf J ξ y)).comp (deltaMap α.dom (D.strAt p) y) :=
  (D.exists_thetaOp hU hR hp hs h').choose_spec.choose_spec.1 ξ y

lemma thetaOpInv_thetaOp (ξ) : D.thetaOpInv hU hR hp hs h' 0 (D.thetaOp hU hR hp hs h' 0 ξ) = ξ :=
  (D.exists_thetaOp hU hR hp hs h').choose_spec.choose_spec.2.1 ξ

lemma thetaOp_thetaOpInv (ξ) : D.thetaOp hU hR hp hs h' 0 (D.thetaOpInv hU hR hp hs h' 0 ξ) = ξ :=
  (D.exists_thetaOp hU hR hp hs h').choose_spec.choose_spec.2.2 ξ

/-! ## 4. The part in the direction of the deformations -/

/-- The inclusion `v˙ ↦ (v˙, 0)`. -/
def defInc : D.family.𝔡.E →L[ℝ] D.ParSp 0 :=
  (ContinuousLinearMap.inr ℝ (α.dom.nodes → ℂ) ((D.Vsp.prod D.Eu) 0)).comp
    (ContinuousLinearMap.inl ℝ (D.Vsp 0) (D.Eu 0))

omit [IsEmpty α.dom.nodes] in
lemma defInc_mem_smooth (v : D.family.𝔡.E) : D.defInc v ∈ D.ParSp.smooth := by
  refine D.ParSp.mem_smooth_iff.2 fun k => ⟨((0, (v, 0)) : D.ParSp k), ?_⟩
  rw [parDom_toBase]
  refine Prod.ext rfl ?_
  rw [ScBanach.prod_toBase]
  exact Prod.ext (ScBanach.const_toBase _ k _) (map_zero _)

lemma eq_defInc_add_etaInc (x : D.ParSp 0) : x = D.defInc x.2.1 + D.etaInc x.2.2 :=
  Prod.ext (Subsingleton.elim (α := α.dom.nodes → ℂ) _ _) (Prod.ext (add_zero _).symm (zero_add _).symm)

/-- **The term `A(v˙)` of (5.90)**: with `j˙ = Dj(v) v˙`, `w = exp_u(η₀)` and `∂̄w = ½ (Tw + J(w) ∘ Tw ∘ j(v))`, it is
`½ J(w) ∘ Tw ∘ j˙ + ½ ∂̄w ∘ δ(v)⁻¹ ∘ j ∘ j˙`.  The second summand comes from the derivative of `δ(v)` and vanishes if `∂̄w = 0`. -/
def paramForm (J : AlmostComplexStructure E Q) (hp : p ∈ D.fillDom) (v : D.family.𝔡.E) (y : α.dom.S) : E2 →L[ℝ] E :=
  (1 / 2 : ℝ) • (J.J (D.mapOf p y)).comp ((dAt (D.mapOf p) y : E2 →L[ℝ] E).comp ((D.ksAt hp v).val y)) +
    (1 / 2 : ℝ) • (dbarStr J (D.strAt p) (D.mapOf p) y).comp
      ((Ring.inverse (deltaMap α.dom (D.strAt p) y)).comp ((α.dom.j.J y).comp ((D.ksAt hp v).val y)))

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hR in
/-- **The derivative of `f̂` in the direction of the deformations.** -/
theorem transport_formOf_scDeriv_defInc {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z ∈ D.fillDom) (v : D.family.𝔡.E) (y : α.dom.S) :
    ((D.L.transport J (α.u y) (D.secOf (D.ParSp.toBase 1 z) y) : E →L[ℝ] E).comp
      (D.formOf J (scDeriv D.fillDom (fill hβ hU) z (D.defInc v)) y)).comp (deltaMap α.dom (D.strAt (D.ParSp.toBase 1 z)) y) =
        D.paramForm J hz v y := by
  set p := D.ParSp.toBase 1 z
  have hn : y ∉ nodalPts α.dom := notMem_nodalPts_of_isEmpty y
  let κ : ℝ → AlmostComplexStructure E2 α.dom.S := fun t => D.family.𝔡.j (p.2.1 + t • v)
  have hκ0 : κ 0 = D.strAt p := congrArg D.family.𝔡.j (by rw [zero_smul, add_zero])
  set A : E2 →L[ℝ] E2 := (D.ksAt hz v).val y with hA
  have hκ : HasDerivAt (fun t => (κ t).J y) A 0 :=
    hasDerivAt_line ((SmoothFamilyAt.contDiffAt (D.family.𝔡.smooth _ (D.v_mem_of_fillDom hz)) y).differentiableAt
      (by simp)).hasFDerivAt v
  have hdom : ∀ᶠ t : ℝ in 𝓝 0, p + t • D.defInc v ∈ D.fillDom :=
    (by fun_prop : Continuous fun t : ℝ => p + t • D.defInc v).continuousAt.preimage_mem_nhds
      (by rw [zero_smul, add_zero]; exact D.isOpen_fillDom.mem_nhds hz)
  have hsec : ∀ t : ℝ, D.secOf (p + t • D.defInc v) = D.secOf p := fun t =>
    congrArg D.sec (show p.2.2 + t • (0 : D.Eu 0) = p.2.2 by rw [smul_zero, add_zero])
  -- the section along the line
  set S' := D.formOf J (scDeriv D.fillDom (fill hβ hU) z (D.defInc v)) y
  let G : ℝ → E2 →L[ℝ] E := fun t => crSection α.u J D.L (κ t) (D.secOf p) y
  have h2 : HasDerivAt G S' 0 := by
    let ev : D.Fu J 0 →L[ℝ] (E2 →L[ℝ] E) :=
      ⟨(LinearMap.proj y : Form E α.dom →ₗ[ℝ] _).comp (D.formOf J), D.centre.continuous_form y⟩
    refine (ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_scDeriv_line D.isOpen_fillDom (isScSmooth_fill hβ hU) hz (D.defInc_mem_smooth v))).congr_of_eventuallyEq ?_
    filter_upwards [hdom] with t ht
    refine Eq.trans ?_ (congrFun (D.formOf_fill_of_isEmpty hβ hU ht) y).symm
    rw [hsec]; rfl
  have hδ' : HasDerivAt (fun t => deltaMap α.dom (κ t) y) (-((1 / 2 : ℝ) • (α.dom.j.J y).comp A)) 0 := by
    have h5 := (ContinuousLinearMap.compL ℝ E2 E2 E2 (α.dom.j.J y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hκ
    have h6 := (h5.const_sub (1 : E2 →L[ℝ] E2)).const_smul (1 / 2 : ℝ)
    rw [smul_neg] at h6
    exact h6
  set Γ : E →L[ℝ] E := D.L.transport J (α.u y) (D.secOf p y) with hΓ
  have hΓu : IsUnit Γ := by
    have h := (D.units_secOf hU hR hz y ⟨zero_le_one, le_rfl⟩).1.2
    rw [one_smul] at h; exact h
  have hΓi : ∀ b, Γ (Ring.inverse Γ b) = b := fun b =>
    congrArg (fun T : E →L[ℝ] E => T b) (Ring.mul_inverse_cancel _ hΓu)
  set W : E2 →L[ℝ] E := dAt (D.mapOf p) y
  let Jw : E →L[ℝ] E := J.J (D.mapOf p y)
  -- the right hand side
  have h3 : HasDerivAt (fun t => (Ring.inverse Γ).comp (dbarStr J (κ t) (D.mapOf p) y))
      ((Ring.inverse Γ).comp ((1 / 2 : ℝ) • Jw.comp (W.comp A))) 0 := by
    let R : (E2 →L[ℝ] E2) →L[ℝ] (E2 →L[ℝ] E) := (ContinuousLinearMap.compL ℝ E2 E E (Ring.inverse Γ)).comp
      ((1 / 2 : ℝ) • (ContinuousLinearMap.compL ℝ E2 E E Jw).comp (ContinuousLinearMap.compL ℝ E2 E2 E W))
    have h4 := (R.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hκ).const_add ((Ring.inverse Γ).comp ((1 / 2 : ℝ) • W))
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun t => ContinuousLinearMap.ext fun b => ?_)
    change Ring.inverse Γ ((1 / 2 : ℝ) • (W b + Jw (W ((κ t).J y b)))) =
      Ring.inverse Γ ((1 / 2 : ℝ) • W b) + Ring.inverse Γ ((1 / 2 : ℝ) • Jw (W ((κ t).J y b)))
    rw [smul_add, map_add]
  have h1 := (h2.clm_comp hδ').congr_of_eventuallyEq (f₁ := fun t => (Ring.inverse Γ).comp (dbarStr J (κ t) (D.mapOf p) y)) (by
    filter_upwards [hdom] with t ht
    have a2 : IsUnit (deltaMap α.dom (κ t) y) := D.isUnit_deltaMap (D.v_mem_of_fillDom ht) y
    refine ContinuousLinearMap.ext fun b => ?_
    change _ = crSection α.u J D.L (κ t) (D.secOf p) y (deltaMap α.dom (κ t) y b)
    rw [crSection_off hn]
    exact (congrArg (fun b => Ring.inverse Γ (dbarStr J (κ t) (D.mapOf p) y b))
      (congrArg (fun T : E2 →L[ℝ] E2 => T b) (Ring.inverse_mul_cancel _ a2))).symm)
  have h4 := h1.unique h3
  refine ContinuousLinearMap.ext fun b => ?_
  have h5 := congrArg Γ (congrArg (fun T : E2 →L[ℝ] E => T b) h4)
  have hG : G 0 = (Ring.inverse Γ ∘L dbarStr J (D.strAt p) (D.mapOf p) y) ∘L Ring.inverse (deltaMap α.dom (D.strAt p) y) := by
    change crSection α.u J D.L (κ 0) (D.secOf p) y = _
    rw [hκ0, crSection_off hn]; rfl
  rw [hG, hκ0] at h5
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, neg_apply, map_add, map_neg, map_smul, hΓi] at h5
  change Γ (S' (deltaMap α.dom (D.strAt p) y b)) = (1 / 2 : ℝ) • Jw (W (A b)) + (1 / 2 : ℝ) •
    dbarStr J (D.strAt p) (D.mapOf p) y (Ring.inverse (deltaMap α.dom (D.strAt p) y) (α.dom.j.J y (A b)))
  rw [← h5]; abel

/-! ## 5. The identities (5.90) and (5.91) -/

include hU hR hp hs in
private theorem exists_paramOp : ∃ T : D.family.𝔡.E →L[ℝ] h'.forms (D.complexAt J h') 0,
    ∀ v y, h'.form (D.complexAt J h') (T v) y = D.paramForm J hp v y := by
  obtain ⟨z, rfl⟩ := D.ParSp.mem_smooth_iff.1 hs 1
  refine ⟨D.thetaOp hU hR hp hs h' 0 ∘L scDeriv D.fillDom (fill Neck.isCutoff_stdCutoff hU) z ∘L D.defInc, fun v y => ?_⟩
  exact (D.form_thetaOp hU hR hp hs h' _ y).trans (D.transport_formOf_scDeriv_defInc hU hR Neck.isCutoff_stdCutoff hp v y)

/-- The operator `v˙ ↦ A(v˙)` of `paramForm` into the forms along `w`. -/
def paramOp : D.family.𝔡.E →L[ℝ] h'.forms (D.complexAt J h') 0 := (D.exists_paramOp hU hR hp hs h').choose

lemma form_paramOp (v : D.family.𝔡.E) (y : α.dom.S) :
    h'.form (D.complexAt J h') (D.paramOp hU hR hp hs h' v) y = D.paramForm J hp v y :=
  (D.exists_paramOp hU hR hp hs h').choose_spec v y

/-- **The operator `L_q` along `w = exp_u(η₀)`**, `q = (v, η₀)`, of (5.90):
`L_q(v˙, ζ) = D_w ζ + A(v˙)`, with the linearized Cauchy–Riemann operator `D_w ζ = ½ (∇ζ + J(w) ∘ ∇ζ ∘ j(v)) + B ζ` along the
map `w : (S, j(v)) → Q`. -/
def linearizedAt : (D.family.𝔡.E × h'.sections 0) →L[ℝ] h'.forms (D.complexAt J h') 0 :=
  (linearizedCR (X := D.domAt p) J D.L h'.smooth).op h' 0 ∘L ContinuousLinearMap.snd ℝ _ _ +
    D.paramOp hU hR hp hs h' ∘L ContinuousLinearMap.fst ℝ _ _

lemma linearizedAt_apply (x : D.family.𝔡.E × h'.sections 0) : D.linearizedAt hU hR hp hs h' x =
    (linearizedCR (X := D.domAt p) J D.L h'.smooth).op h' 0 x.2 + D.paramOp hU hR hp hs h' x.1 := rfl

/-- **The map `Φ~ : (v˙, η˙) ↦ (v˙, D₂exp(η₀) η˙)`** of (5.91). -/
def tangentChange : D.ParSp 0 →L[ℝ] D.family.𝔡.E × h'.sections 0 :=
  ((ContinuousLinearMap.fst ℝ (D.Vsp 0) (D.Eu 0)) ∘L (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) _)).prod
    (D.fibreOp hU hR hp hs h' 0 ∘L D.incE ∘L (ContinuousLinearMap.snd ℝ (D.Vsp 0) (D.Eu 0)) ∘L
      (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) _))

lemma tangentChange_apply (x : D.ParSp 0) :
    D.tangentChange hU hR hp hs h' x = (x.2.1, D.fibreOp hU hR hp hs h' 0 (D.incE x.2.2)) := rfl

/-- **The linearization in the direction of `η` along `w`**: `Θ (D f̂(q)(0, η˙)) = D_w ζ + K ζ` with `ζ = D₂exp(η₀) η˙`. -/
private theorem exists_scPlus_eta : ∃ (K : ScPlus h'.sections (h'.forms (D.complexAt J h'))) (B : α.dom.S → E →L[ℝ] (E2 →L[ℝ] E)),
    (∀ ζ y, h'.form (D.complexAt J h') (K.toScOperator 0 ζ) y = B y (h'.sec ζ y)) ∧
      ∀ η : D.centre.sections 0, ∀ ξ : D.Fu J 0,
        D.formOf J ξ = crDer α.u J D.L (D.strAt p) (D.secOf p) (D.centre.sec η) →
          D.thetaOp hU hR hp hs h' 0 ξ = (linearizedCR (X := D.domAt p) J D.L h'.smooth).op h' 0 (D.fibreOp hU hR hp hs h' 0 η) +
            K.toScOperator 0 (D.fibreOp hU hR hp hs h' 0 η) := by
  have hu := D.centre.smooth
  have hk := D.coreSection_domAt (D.isCoreSection_secOf hU hR hp hs)
  let Φ := D.fibreAt hU hR hp hs h'
  let C := frozenCR (X := D.domAt p) hu hk
  -- the derivative of the section as an operator along `w`
  let N : CROperator (D.complexAt J h') := Φ.symm.transport h'.smooth.continuous hu.continuous C
  let L := linearizedCR (X := D.domAt p) J D.L h'.smooth
  obtain ⟨K, hK⟩ := CROperator.exists_scPlus_sub h' L N
  obtain ⟨B, hB⟩ := N.exists_zerothOrder L h'.smooth
  refine ⟨K, B, fun ζ y => ?_, fun η ξ hξ => ?_⟩
  · rw [hK, map_sub, CROperator.op_spec, CROperator.op_spec, Pi.sub_apply,
      hB (δ 0) (h'.nonneg 0) (h'.lt 0) _ (h'.secClass_sec ζ) y, add_sub_cancel_left]
  · rw [hK, add_sub_cancel]
    refine h'.form_injective (funext fun y => ?_)
    rw [D.form_thetaOp hU hR hp hs h', CROperator.op_spec, hξ]
    have h1 : h'.sec (D.fibreOp hU hR hp hs h' 0 η) = Φ.mapSec (D.centre.sec η) := funext fun y =>
      (D.sec_fibreOp hU hR hp hs h' η y).trans (fibreIso_T (X := D.domAt p) hu hk h'.smooth y (D.centre.sec η y)).symm
    have h2 : N.toFun (h'.sec (D.fibreOp hU hR hp hs h' 0 η)) = Φ.mapForm (C.toFun (D.centre.sec η)) := by
      rw [h1]
      change Φ.symm.symm.mapForm (C.toFun (Φ.symm.mapSec (Φ.mapSec (D.centre.sec η)))) = _
      rw [Φ.mapSec_symm]; rfl
    rw [h2]
    have h3 := transport_crDer (X := D.domAt p) hu hk h'.smooth (D.centre.sec η) y
    refine Eq.trans ?_ h3
    refine (ContinuousLinearMap.comp_assoc _ _ _).trans
      (congrArg (fun T : E2 →L[ℝ] E => (D.L.transport J (α.u y) (D.secOf p y) : E →L[ℝ] E).comp T) ?_)
    exact congrFun (shiftForm_crDer (X := α.dom) (κ := D.strAt p) (u := α.u) (J := J) (L := D.L) (k := D.secOf p)
      (D.isUnit_deltaMap (D.v_mem_of_fillDom hp)) (D.centre.sec η)) y

/-- **The linearization of the filled section at a smooth point `q = (v, η₀)`, (5.90) and (5.91)**, for good data at a map on a
surface without nodes.  Let `w = exp_u(η₀)`.  For all tangent vectors `x = (v˙, η˙)`

`Γ(w, u) ∘ (D f̂(q) x) ∘ δ(v) = L_q(v˙, ζ) + K ζ`,  `ζ = D₂exp(η₀) η˙`,  `L_q(v˙, ζ) = D_w ζ + A(v˙)`,

where `D_w` is the linearized Cauchy–Riemann operator along `w : (S, j(v)) → Q`, `A` is the operator `paramForm` on the
finite-dimensional space of the deformations, and `K` is an operator of order zero, `(K ζ)(y) = B(y) ζ(y)`, and an sc⁺-operator.
In (5.90) the terms of order zero belong to `L_q`. -/
theorem exists_scPlus_linearization {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z ∈ D.fillDom)
    (hs : D.ParSp.toBase 1 z ∈ D.ParSp.smooth)
    {A' : HolAtlas (E := E) (X := D.domAt (D.ParSp.toBase 1 z)) (D.mapOf (D.ParSp.toBase 1 z))} (h' : IsCentre A' δ) :
    ∃ (K : ScPlus h'.sections (h'.forms (D.complexAt J h'))) (B : α.dom.S → E →L[ℝ] (E2 →L[ℝ] E)),
      (∀ ζ y, h'.form (D.complexAt J h') (K.toScOperator 0 ζ) y = B y (h'.sec ζ y)) ∧
        ∀ x : D.ParSp 0, D.thetaOp hU hR hz hs h' 0 (scDeriv D.fillDom (fill hβ hU) z x) =
          (linearizedCR (X := D.domAt (D.ParSp.toBase 1 z)) J D.L h'.smooth).op h' 0 (D.fibreOp hU hR hz hs h' 0 (D.incE x.2.2)) +
            D.paramOp hU hR hz hs h' x.2.1 + K.toScOperator 0 (D.fibreOp hU hR hz hs h' 0 (D.incE x.2.2)) := by
  obtain ⟨K, B, hB, hK⟩ := D.exists_scPlus_eta hU hR hz hs h'
  refine ⟨K, B, hB, fun x => ?_⟩
  obtain ⟨B₁, -, h1⟩ := D.exists_etaFamily hβ hU hz
  obtain ⟨h2, h3⟩ := h1.self_of_nhds x.2.2
  have h4 := hK (D.incE x.2.2) (scDeriv D.fillDom (fill hβ hU) z (D.etaInc x.2.2)) (by rw [h2]; exact h3 _)
  have h5 : D.thetaOp hU hR hz hs h' 0 (scDeriv D.fillDom (fill hβ hU) z (D.defInc x.2.1)) = D.paramOp hU hR hz hs h' x.2.1 :=
    h'.form_injective (funext fun y => (D.form_thetaOp hU hR hz hs h' _ y).trans
      ((D.transport_formOf_scDeriv_defInc hU hR hβ hz x.2.1 y).trans (D.form_paramOp hU hR hz hs h' x.2.1 y).symm))
  conv_lhs => rw [D.eq_defInc_add_etaInc x, map_add, map_add, h4, h5]
  abel

/-- **(5.91)**: `Θ_q ∘ D f̂(q) = L_q ∘ Φ~_q + K ∘ D₂exp(η₀)`, with an sc⁺-operator `K`. -/
theorem exists_scPlus_thetaOp_comp {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z ∈ D.fillDom)
    (hs : D.ParSp.toBase 1 z ∈ D.ParSp.smooth)
    {A' : HolAtlas (E := E) (X := D.domAt (D.ParSp.toBase 1 z)) (D.mapOf (D.ParSp.toBase 1 z))} (h' : IsCentre A' δ) :
    ∃ K : ScPlus h'.sections (h'.forms (D.complexAt J h')),
      D.thetaOp hU hR hz hs h' 0 ∘L scDeriv D.fillDom (fill hβ hU) z =
        D.linearizedAt hU hR hz hs h' ∘L D.tangentChange hU hR hz hs h' +
          K.toScOperator 0 ∘L ContinuousLinearMap.snd ℝ _ _ ∘L D.tangentChange hU hR hz hs h' := by
  obtain ⟨K, -, -, hK⟩ := D.exists_scPlus_linearization hU hR hβ hz hs h'
  exact ⟨K, ContinuousLinearMap.ext hK⟩

/-- **The linearization `D f̂(q)` and `Θ_q⁻¹ ∘ L_q ∘ Φ~_q` differ by a compact operator.** -/
theorem isCompactOperator_scDeriv_sub {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z ∈ D.fillDom)
    (hs : D.ParSp.toBase 1 z ∈ D.ParSp.smooth)
    {A' : HolAtlas (E := E) (X := D.domAt (D.ParSp.toBase 1 z)) (D.mapOf (D.ParSp.toBase 1 z))} (h' : IsCentre A' δ) :
    IsCompactOperator (scDeriv D.fillDom (fill hβ hU) z -
      D.thetaOpInv hU hR hz hs h' 0 ∘L D.linearizedAt hU hR hz hs h' ∘L D.tangentChange hU hR hz hs h') := by
  obtain ⟨K, hK⟩ := D.exists_scPlus_thetaOp_comp hU hR hβ hz hs h'
  have h1 : scDeriv D.fillDom (fill hβ hU) z -
      D.thetaOpInv hU hR hz hs h' 0 ∘L D.linearizedAt hU hR hz hs h' ∘L D.tangentChange hU hR hz hs h' =
        D.thetaOpInv hU hR hz hs h' 0 ∘L K.toScOperator 0 ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
          D.tangentChange hU hR hz hs h' := ContinuousLinearMap.ext fun x => by
    have h2 := congrArg (D.thetaOpInv hU hR hz hs h' 0) (congrArg (fun T => T x) hK)
    simp only [ContinuousLinearMap.comp_apply, add_apply, map_add, thetaOpInv_thetaOp] at h2
    simp only [ContinuousLinearMap.comp_apply, sub_apply]
    rw [h2, add_sub_cancel_left]
  rw [h1]
  exact ((K.isCompactOperator 0).comp_clm
    (ContinuousLinearMap.snd ℝ _ _ ∘L D.tangentChange hU hR hz hs h')).clm_comp (D.thetaOpInv hU hR hz hs h' 0)

/-- **The same for the operator `D_w ∘ D₂exp(η₀)`, extended by `0` on the deformations**: the operators `D f̂(q)` and
`Θ_q⁻¹ ∘ D_w ∘ D₂exp(η₀)` differ by a compact operator. -/
theorem isCompactOperator_scDeriv_sub_linearizedCR {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z ∈ D.fillDom)
    (hs : D.ParSp.toBase 1 z ∈ D.ParSp.smooth)
    {A' : HolAtlas (E := E) (X := D.domAt (D.ParSp.toBase 1 z)) (D.mapOf (D.ParSp.toBase 1 z))} (h' : IsCentre A' δ) :
    IsCompactOperator (scDeriv D.fillDom (fill hβ hU) z - D.thetaOpInv hU hR hz hs h' 0 ∘L
      (linearizedCR (X := D.domAt (D.ParSp.toBase 1 z)) J D.L h'.smooth).op h' 0 ∘L
        ContinuousLinearMap.snd ℝ _ _ ∘L D.tangentChange hU hR hz hs h') := by
  have : FiniteDimensional ℝ D.family.𝔡.E := FiniteDimensional.complexToReal _
  have : ProperSpace D.family.𝔡.E := FiniteDimensional.proper ℝ _
  have h1 : IsCompactOperator (D.paramOp hU hR hz hs h') :=
    isCompactOperator_of_locallyCompactSpace_rng (D.paramOp hU hR hz hs h')
  have h2 := (h1.comp_clm (ContinuousLinearMap.fst ℝ _ _ ∘L D.tangentChange hU hR hz hs h')).clm_comp
    (D.thetaOpInv hU hR hz hs h' 0)
  have h3 := (D.isCompactOperator_scDeriv_sub hU hR hβ hz hs h').add h2
  obtain ⟨S, hS, h4⟩ := h3
  refine ⟨S, hS, mem_of_superset h4 fun x hx => ?_⟩
  refine (congrArg (· ∈ S) ?_).mpr hx
  change scDeriv D.fillDom (fill hβ hU) z x - D.thetaOpInv hU hR hz hs h' 0 _ =
    scDeriv D.fillDom (fill hβ hU) z x - D.thetaOpInv hU hR hz hs h' 0 (_ + D.paramOp hU hR hz hs h' x.2.1) +
      D.thetaOpInv hU hR hz hs h' 0 (D.paramOp hU hR hz hs h' x.2.1)
  rw [map_add, sub_add_eq_sub_sub, sub_add_cancel]; rfl

end GoodData

end GWMemoir.General
