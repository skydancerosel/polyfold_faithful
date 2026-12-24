import GWMemoir.General.OrientationTangentSlices
import GWMemoir.General.TransportForms
import GWMemoir.General.JFamilyCayley

/-!
# The complex structures of the tangent spaces along a path of almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, the paragraph after Remark 1.13
(pp. 9–10), and Appendix 5.11.

Let `J_t` be a path of almost complex structures with `(1 + χ(t) S) J_t = J_0 (1 + χ(t) S)` for a field `S` of endomorphisms of
`TQ`.  At a point `p` of a good uniformizing family over a map on a surface without nodes, with the map `w = exp_u(η)`, the complex
structure `J_t(w)`, carried to `u^*TQ` by the derivative of `exp`, acts on the sections along `u`.  With the bounded operator `Ŝ`
which `S(w)` defines in the same way, this action is `(1 + χ(t) Ŝ)⁻¹ Ĵ_0 (1 + χ(t) Ŝ)`.  Therefore it is continuous in `t` for
the operator norm.

## Main results

* `pullEndo`: the endomorphism `T exp_q(w)⁻¹ ∘ T(exp_q w) ∘ T exp_q(w)` of `T_qQ` for a field `T` of endomorphisms;
* `isBundleMap_pullEndo`: along maps and sections of class `m` it is of class `m`;
* **`GoodData.exists_fieldOp`**: the bounded operator on the sections given by a smooth field of endomorphisms;
* **`GoodData.continuous_gaugeOp_path`**: the operators `η ↦ M⁻¹ J_t M η` are continuous in `t`;
* **`GoodData.continuous_tangentField_path`**: the complex structures of the tangent space are continuous in `t`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir.General

open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Fields of endomorphisms, carried back by the derivative of `exp` -/

/-- **The endomorphism `T exp_q(w)⁻¹ ∘ T(exp_q w) ∘ T exp_q(w)`** of `T_qQ`. -/
def pullEndo (T : Q → E →L[ℝ] E) (L : LocalAddition E Q) (q : Q) (w : E) : E →L[ℝ] E :=
  (Ring.inverse (L.dex q w)).comp ((T (L.ex ⟨q, w⟩)).comp (L.dex q w))

section PullEndo

variable {L : LocalAddition E Q} {T T' : Q → E →L[ℝ] E} {q : Q} {w : E}

lemma dex_pullEndo (h : IsUnit (L.dex q w)) (v : E) : L.dex q w (pullEndo T L q w v) = T (L.ex ⟨q, w⟩) (L.dex q w v) :=
  congrArg (fun R : E →L[ℝ] E => R (T (L.ex ⟨q, w⟩) (L.dex q w v))) (Ring.mul_inverse_cancel _ h)

lemma dex_injective (h : IsUnit (L.dex q w)) : Injective (L.dex q w) := fun v v' hv => by
  have h1 := fun v => congrArg (fun R : E →L[ℝ] E => R v) (Ring.inverse_mul_cancel _ h)
  exact (h1 v).symm.trans ((congrArg (fun v : E => (Ring.inverse (L.dex q w) : E →L[ℝ] E) v) hv).trans (h1 v'))

/-- The complex structure `M⁻¹ J M` is the structure `J(exp_q w)`, carried back. -/
lemma gaugeJ_eq_pullEndo {J : AlmostComplexStructure E Q} (h1 : IsUnit (L.transport J q w)) (h2 : IsUnit (L.dex q w)) :
    gaugeJ J L q w = pullEndo J.J L q w :=
  ContinuousLinearMap.ext fun v => dex_injective h2 ((GoodData.dex_gaugeJ h1 h2 v).trans (dex_pullEndo h2 v).symm)

section Coordinates

variable {H F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [TopologicalSpace H] {I₀ : ModelWithCorners ℝ F₀ H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] {f g h : N → Q} {φ ψ : N → E →L[ℝ] E} {x₀ : N}

private lemma mem_source_near {f : N → Q} (hf : ContinuousAt f x₀) : ∀ᶠ x in 𝓝 x₀, f x ∈ (chartAt E (f x₀)).source :=
  hf.preimage_mem_nhds ((chartAt E (f x₀)).open_source.mem_nhds (mem_chart_source E _))

/-- Smooth families of linear maps can be composed. -/
theorem contMDiffAt_inTC_comp (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) (hh : ContinuousAt h x₀)
    (hφ : ContMDiffAt I₀ 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC f g φ x₀) x₀) (hψ : ContMDiffAt I₀ 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC g h ψ x₀) x₀) :
    ContMDiffAt I₀ 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC f h (fun x => (ψ x).comp (φ x)) x₀) x₀ := by
  refine (hψ.clm_comp hφ).congr_of_eventuallyEq ?_
  filter_upwards [mem_source_near (E := E) hf, mem_source_near (E := E) hg, mem_source_near (E := E) hh] with x a b c
  exact inTC_comp (φ := φ) (ψ := ψ) a b c

/-- Smooth families of linear maps can be inverted, where they are invertible. -/
theorem contMDiffAt_inTC_inverse (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀)
    (hφ : ContMDiffAt I₀ 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC f g φ x₀) x₀) (hu : IsUnit (φ x₀)) :
    ContMDiffAt I₀ 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC g f (fun x => Ring.inverse (φ x)) x₀) x₀ ∧ ∀ᶠ x in 𝓝 x₀, IsUnit (φ x) := by
  have h0 := (isUnit_inTC_iff (φ := φ) (x₀ := x₀) (mem_chart_source E (f x₀)) (mem_chart_source E (g x₀))).2 hu
  have h1 : ∀ᶠ x in 𝓝 x₀, IsUnit (φ x) := by
    filter_upwards [mem_source_near (E := E) hf, mem_source_near (E := E) hg, hφ.continuousAt.eventually_mem (Units.isOpen.mem_nhds h0)]
      with x a b c
    exact (isUnit_inTC_iff (φ := φ) a b).1 c
  obtain ⟨r, hr⟩ := h0
  have h3 := contDiffAt_ringInverse ℝ (n := ∞) r
  rw [hr] at h3
  refine ⟨(h3.contMDiffAt.comp x₀ hφ).congr_of_eventuallyEq ?_, h1⟩
  filter_upwards [mem_source_near (E := E) hf, mem_source_near (E := E) hg, h1] with x a b c
  exact inTC_ringInverse a b c

end Coordinates

/-- The fields carried back are smooth in `(q, w)`, in coordinates. -/
theorem contMDiffAt_pullEndo (hT : IsSmoothEndo T) {x₀ : TangentBundle 𝓘(ℝ, E) Q} (hx₀ : x₀ ∈ L.O)
    (hd : IsUnit (L.dex x₀.proj x₀.2 : E →L[ℝ] E)) :
    ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (fun x => x.proj)
      (fun x => pullEndo T L x.proj x.2) x₀) x₀ ∧ ∀ᶠ x : TangentBundle 𝓘(ℝ, E) Q in 𝓝 x₀, IsUnit (L.dex x.proj x.2 : E →L[ℝ] E) := by
  have hex := contMDiffAt_ex_of_mem L hx₀
  have hpr := continuous_proj'.continuousAt (x := x₀)
  have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC L.ex L.ex (fun x => T (L.ex x)) x₀) x₀ :=
    (hT (L.ex x₀)).comp x₀ hex
  have h2 := contMDiffAt_dex L hx₀
  have h3 := contMDiffAt_inTC_inverse (φ := fun x : TangentBundle 𝓘(ℝ, E) Q => (L.dex x.proj x.2 : E →L[ℝ] E)) hpr
    hex.continuousAt h2 hd
  have h4 := contMDiffAt_inTC_comp hpr hex.continuousAt hex.continuousAt h2 h1
  exact ⟨contMDiffAt_inTC_comp hpr hex.continuousAt hpr h4 h3.1, h3.2⟩

variable {n : ℕ} {X : NodalSurface n} {u : X.S → Q} {k m : ℕ} {δ : ℝ} {ζ η : Section E X}

/-- **Along maps and sections of class `m` the fields carried back are of class `m`.** -/
theorem isBundleMap_pullEndo (hT : IsSmoothEndo T) (hm : 3 ≤ m) (hu : MapClass (E := E) m 0 u) (hζ : SecClass m 0 u ζ)
    (hO : InDomain L u ζ) (hd : ∀ y, IsUnit (L.dex (u y) (ζ y))) :
    IsBundleMap m u u fun y => pullEndo T L (u y) (ζ y) := fun y => by
  refine ⟨_, chartAt_mem (u y), _, chartAt_mem (u y), mem_chart_source E _, mem_chart_source E _,
    ptClass_comp_vecAt hm hu hζ (F := fun x : TangentBundle 𝓘(ℝ, E) Q => (rd (chartAt E (u y)) x.proj).comp
      ((pullEndo T L x.proj x.2).comp (rdInv (chartAt E (u y)) x.proj))) ?_⟩
  filter_upwards [(continuous_proj'.continuousAt (x := (vecAt u ζ y : TangentBundle 𝓘(ℝ, E) Q))).eventually_mem
      ((chartAt E (u y)).open_source.mem_nhds (mem_chart_source E _)), L.isOpen.mem_nhds (hO y),
    (contMDiffAt_pullEndo hT (hO y) (hd y)).2] with x a b c
  exact contMDiffAt_read (f := fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (g := fun x => x.proj)
    (φ := fun x => pullEndo T L x.proj x.2) contMDiff_proj.contMDiffAt contMDiff_proj.contMDiffAt
    (contMDiffAt_pullEndo hT b c).1 (chartAt_mem _) (chartAt_mem _) a a

/-- Bundle maps of class `k` preserve the sections of class `(k, δ)`, for a surface without nodes. -/
theorem secClass_bundleMap [hN : IsEmpty X.nodes] {R : X.S → E →L[ℝ] E} (hk : 3 ≤ k) (hu : MapClass (E := E) k 0 u)
    (hR : IsBundleMap k u u R) (hη : SecClass k δ u η) : SecClass k δ u fun y => R y (η y) := fun y => by
  have hy : y ∉ nodalPts X := by rintro ⟨e, he, -⟩; exact hN.false ⟨e, he⟩
  obtain ⟨ψ, h1, ψ', h1', h2, h2', h3⟩ := hR y
  have h4 : PtClass k 0 (secRead u ψ η) y := by
    obtain ⟨θ, a, b, c⟩ := hη y
    have h5 : SecClass k 0 u η := fun z => by
      have hz : z ∉ nodalPts X := by rintro ⟨e, he, -⟩; exact hN.false ⟨e, he⟩
      obtain ⟨θ, a, b, c⟩ := hη z
      exact ⟨θ, a, b, c.1, fun h => (hz h).elim⟩
    exact h5.read hk hu h1 h2
  have h6 : PtClass k 0 (secRead u ψ' fun z => R z (η z)) y := (h3.clm_apply hk h4).congr (by
    filter_upwards [eventually_source hu.continuous h2] with z hz
    change rd ψ' (u z) (R z (rdInv ψ (u z) (rd ψ (u z) (η z)))) = rd ψ' (u z) (R z (η z))
    rw [rdInv_rd h1 hz])
  exact ⟨ψ', h1', h2', h6.1, fun h => (hy h).elim⟩

end PullEndo

/-! ## 2. The operators on the sections -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)
  {J : AlmostComplexStructure E Q} [IsEmpty α.dom.nodes]

/-- `R` is the operator which the field `T` defines on the sections at the point `p`. -/
def IsFieldOp (T : Q → E →L[ℝ] E) (p : D.ParSp 0) (R : D.centre.sections 0 →L[ℝ] D.centre.sections 0) : Prop :=
  ∀ x y, (D.centre.sec (R x) y : E) = pullEndo T D.L (α.u y) (D.secOf p y) (D.centre.sec x y)

/-- **The bounded operator given by a smooth field of endomorphisms.** -/
theorem exists_fieldOp (hU : D.IsShort J) (hR : D.IsWithinExpRadius) {T : Q → E →L[ℝ] E} (hT : IsSmoothEndo T)
    {p : D.ParSp 0} (hp : p ∈ D.fillDom) : ∃ R, D.IsFieldOp T p R := by
  have e1 : ∀ v, D.centre.secL 0 v = D.centre.sec v := fun v => by rw [IsCentre.secL_apply]; rfl
  have hu := fun y => D.units_secOf hU hR hp y ⟨zero_le_one, le_rfl⟩
  simp only [one_smul] at hu
  have hm : MapClass (E := E) 3 0 α.u := (D.centre.mapClass (n := 0)).mono le_rfl le_rfl (D.centre.nonneg 0)
  have hw : SecClass (3 + 0) (δ 0) α.u (D.secOf p) := by
    have h := D.centre.secClass_secL 0 (D.incE p.2.2)
    rw [e1] at h; exact h
  have hB := isBundleMap_pullEndo hT le_rfl hm (hw.mono le_rfl le_rfl (D.centre.nonneg 0)) (fun y => (hu y).1.1)
    fun y => (hu y).2
  let Φ : D.centre.sections 0 →ₗ[ℝ] Section E α.dom :=
    { toFun := fun x y => pullEndo T D.L (α.u y) (D.secOf p y) (D.centre.sec x y)
      map_add' := fun x x' => funext fun y => by rw [map_add]; exact map_add (pullEndo T D.L (α.u y) (D.secOf p y)) _ _
      map_smul' := fun c x => funext fun y => by rw [map_smul]; exact map_smul (pullEndo T D.L (α.u y) (D.secOf p y)) c _ }
  obtain ⟨R, h⟩ := exists_clm_of_eval (D.centre.secL_injective 0) (D.centre.continuous_secL 0) Φ
    (fun y => (pullEndo T D.L (α.u y) (D.secOf p y)).continuous.comp (D.centre.continuous_sec y)) fun x =>
      D.centre.exists_secL_eq 0 (fun a b hab => (IsEmpty.false (⟨_, hab⟩ : α.dom.nodes)).elim)
        (secClass_bundleMap (R := fun y => pullEndo T D.L (α.u y) (D.secOf p y)) (η := D.centre.sec x) le_rfl hm hB (by have h := D.centre.secClass_secL 0 x; rw [e1] at h; exact h))
  exact ⟨R, fun x y => by have h' := congrFun (h x) y; rw [e1] at h'; exact h'⟩

/-! ## 3. The operators along a path -/

section Path

variable (P : CayleyPath om) (hU : ∀ t, D.IsShort (P.J t)) (hR : D.IsWithinExpRadius) {p : D.ParSp 0} (hp : p ∈ D.fillDom)

/-- The section `T exp_u(η) x` along `exp_u(η)`. -/
private def dsec (p : D.ParSp 0) (x : D.centre.sections 0) (y : α.dom.S) : E :=
  D.L.dex (α.u y) (D.secOf p y) (D.centre.sec x y)

omit [IsEmpty α.dom.nodes] in
private lemma dsec_add (p : D.ParSp 0) (x x' y) : D.dsec p (x + x') y = D.dsec p x y + D.dsec p x' y := by
  rw [dsec, map_add]; exact map_add (D.L.dex (α.u y) (D.secOf p y)) _ _

omit [IsEmpty α.dom.nodes] in
private lemma dsec_smul (p : D.ParSp 0) (c : ℝ) (x y) : D.dsec p (c • x) y = c • D.dsec p x y := by
  rw [dsec, map_smul]; exact map_smul (D.L.dex (α.u y) (D.secOf p y)) c _

include hU hR hp

private lemma isUnit_dex' (y : α.dom.S) : IsUnit (D.L.dex (α.u y) (D.secOf p y)) := by
  have h := D.units_secOf (hU 0) hR hp y ⟨zero_le_one, le_rfl⟩
  simp only [one_smul] at h
  exact h.2

private lemma op_ext {R R' : D.centre.sections 0 →L[ℝ] D.centre.sections 0}
    (h : ∀ x y, D.dsec p (R x) y = D.dsec p (R' x) y) : R = R' :=
  ContinuousLinearMap.ext fun x => D.centre.sec_injective (funext fun y => dex_injective (D.isUnit_dex' P hU hR hp y) (h x y))

private lemma dsec_op {T : Q → E →L[ℝ] E} {R : D.centre.sections 0 →L[ℝ] D.centre.sections 0} (h : D.IsFieldOp T p R)
    (x y) : D.dsec p (R x) y = T (expMap D.L α.u (D.secOf p) y) (D.dsec p x y) := by
  rw [dsec, h x y]; exact dex_pullEndo (D.isUnit_dex' P hU hR hp y) _

private lemma dsec_gaugeOp (t : ℝ) (x y) : D.dsec p (D.gaugeOp (P.J t) p x) y =
    (P.J t).J (expMap D.L α.u (D.secOf p) y) (D.dsec p x y) := by
  have h := D.units_secOf (hU t) hR hp y ⟨zero_le_one, le_rfl⟩
  simp only [one_smul] at h
  rw [dsec, D.isGaugeOp_gaugeOp (hU t) hR hp]
  exact dex_gaugeJ h.1.2 h.2 _

/-- **The operators `η ↦ M⁻¹ J_t M η` are `(1 + χ(t) Ŝ)⁻¹ Ĵ_0 (1 + χ(t) Ŝ)`** with a bounded operator `Ŝ` which does not depend
on `t`. -/
theorem exists_gaugeOp_path : ∃ R : D.centre.sections 0 →L[ℝ] D.centre.sections 0, D.IsFieldOp P.S p R ∧
    ∀ t, IsUnit (1 + P.χ t • R) ∧
      D.gaugeOp (P.J t) p = Ring.inverse (1 + P.χ t • R) * (D.gaugeOp (P.J 0) p * (1 + P.χ t • R)) := by
  obtain ⟨R, hS⟩ := D.exists_fieldOp (hU 0) hR P.isSmoothEndo_S hp
  refine ⟨R, hS, fun t => ?_⟩
  obtain ⟨V, hV⟩ := D.exists_fieldOp (hU 0) hR (P.isoZero t).smooth_inv hp
  have d1 := D.dsec_op P hU hR hp hS
  have d2 := D.dsec_op P hU hR hp hV
  have dU : ∀ x y, D.dsec p ((1 + P.χ t • R) x) y = (P.isoZero t).map (expMap D.L α.u (D.secOf p) y) (D.dsec p x y) :=
    fun x y => by
      change D.dsec p (x + P.χ t • R x) y = _
      rw [dsec_add, dsec_smul, d1]; rfl
  have a1 : V * (1 + P.χ t • R) = 1 := D.op_ext P hU hR hp fun x y => by
    change D.dsec p (V ((1 + P.χ t • R) x)) y = D.dsec p x y
    rw [d2, dU, (P.isoZero t).inv_map]
  have a2 : (1 + P.χ t • R) * V = 1 := D.op_ext P hU hR hp fun x y => by
    change D.dsec p ((1 + P.χ t • R) (V x)) y = D.dsec p x y
    rw [dU, d2, (P.isoZero t).map_inv]
  let r : (D.centre.sections 0 →L[ℝ] D.centre.sections 0)ˣ := ⟨1 + P.χ t • R, V, a2, a1⟩
  have a3 : Ring.inverse (1 + P.χ t • R) = V := Ring.inverse_unit r
  refine ⟨⟨r, rfl⟩, ?_⟩
  rw [a3]
  refine D.op_ext P hU hR hp fun x y => ?_
  change _ = D.dsec p (V (D.gaugeOp (P.J 0) p ((1 + P.χ t • R) x))) y
  rw [d2, D.dsec_gaugeOp P hU hR hp, D.dsec_gaugeOp P hU hR hp, dU, ← (P.isoZero t).comm, (P.isoZero t).inv_map]

/-- **The operators `η ↦ M⁻¹ J_t M η` are continuous in `t`** in the operator norm. -/
theorem continuous_gaugeOp_path : Continuous fun t => D.gaugeOp (P.J t) p := by
  obtain ⟨R, -, h⟩ := D.exists_gaugeOp_path P hU hR hp
  have hc : Continuous fun t => 1 + P.χ t • R := continuous_const.add (P.smooth_χ.continuous.smul continuous_const)
  have e : (fun t => D.gaugeOp (P.J t) p) =
      fun t => Ring.inverse (1 + P.χ t • R) * (D.gaugeOp (P.J 0) p * (1 + P.χ t • R)) := funext fun t => (h t).2
  rw [e]
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨r, hr⟩ := (h t).1
  have h1 : ContinuousAt (fun t => Ring.inverse (1 + P.χ t • R)) t := by
    refine ContinuousAt.comp (g := Ring.inverse) ?_ hc.continuousAt
    rw [← hr]; exact NormedRing.inverse_continuousAt r
  exact h1.mul (continuousAt_const.mul hc.continuousAt)

/-- **The complex structures of the tangent space at a point of the family are continuous in `t`** in the operator norm. -/
theorem continuous_tangentField_path (JW : Module.End ℝ ((α.dom.nodes → ℂ) × D.family.𝔡.E × D.ConstrValues)) :
    Continuous fun t => D.tangentField (P.J t) JW p := by
  have h : Continuous fun t => D.kerOp (P.J t) p :=
    continuous_const.clm_comp (continuous_const.clm_comp ((D.continuous_gaugeOp_path P hU hR hp).clm_comp continuous_const))
  exact (h.clm_comp continuous_const).add continuous_const

end Path

end GoodData

end GWMemoir.General
