import GWMemoir.P1Ori19
import Polyfold.Chapter6.LinSetFredholm

/-!
# The complex orientation and the choice of the complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.11 (the orientation of
the linearized Cauchy–Riemann operators, Proposition 5.39, and its behaviour under changes of
coordinates); J. Fish, H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definitions 6.2.1,
6.6.2.

The linearizations of `∂̄_J` at a stable map are complex linear up to compact operators, for the
complex structure of the sections along the map.  The tangent space of a good uniformizing family
consists of the pairs `(e, η)` where `e` is a deformation of the surface and `η` satisfies the linear
constraints `η(z) ∈ H_z` at the points of the stabilization; these constraints are not complex linear.  The
sections which vanish at the points of the stabilization form a complex subspace `Z` of finite
codimension, and the finite-dimensional quotient `T / Z` has a natural orientation.  This file shows that
these data determine the orientation of the determinant lines.

* `exists_complexEquiv`: two finite-dimensional complex spaces of one dimension are isomorphic.
* **`p1orcRay_eq_of_quotient`**: let `J`, `J'` be complex structures of the finite-dimensional space `V`
  which preserve the subspace `N` and agree on it.  If they induce the same orientation of `V / N`, they
  induce the same orientation of `V`.
* **`p1orcDet_eq_of_quotient`**: for a Fredholm operator `D` which is complex linear for `(J, J_F)` and
  `(J', J_F)`, where `J = J'` on the subspace `Z`, `ker D + Z` is the whole space and `J`, `J'` induce
  the same orientation of `E / Z`, the two complex orientations of `det D` are equal.
* `exists_complexProjection`: a finite-dimensional subspace invariant under `J` and `J'` which contains a
  given complement of `Z`, with a complex linear projection onto it.
* `isScPlusOp_of_finite_range`: an operator with finite-dimensional range in the smooth vectors is an
  sc⁺-operator; `mem_smooth_of_mem_linSet`: the members of `Lin(f, x)` preserve smooth vectors.
* **`p1ohOr_eq_of_quotient`**: the complex orientation of `DET(f, x)` depends only on the complex
  structure of `Z` and on the orientation of `T / Z`.
* **`p1ohOr_conj_of_quotient`**: a conjugation `(A, Γ)` with `Γ` complex linear, `A` complex linear on
  `Z`, and `T / Z → T' / A(Z)` orientation preserving carries the complex orientation of
  `DET(f, x)` to that of `DET(f, x')`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Set Function
open Polyfold Polyfold.ChartPoint

noncomputable section

namespace GWMemoir.General

/-! ## 1. Finite-dimensional spaces -/

section Finite

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {V' : Type*} [AddCommGroup V'] [Module ℝ V']

/-- **Two finite-dimensional complex spaces of the same dimension are isomorphic.** -/
theorem exists_complexEquiv [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] {J : Module.End ℝ V}
    {J' : Module.End ℝ V'} (hJ : J * J = -1) (hJ' : J' * J' = -1)
    (hd : finrank ℝ V = finrank ℝ V') : ∃ g : V ≃ₗ[ℝ] V', ∀ v, g (J v) = J' (g v) := by
  let _ := p1orcMod J hJ
  let _ := p1orcMod J' hJ'
  have := p1orc_isScalarTower J hJ
  have := p1orc_isScalarTower J' hJ'
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have : FiniteDimensional ℂ V' := Module.Finite.of_restrictScalars_finite ℝ ℂ V'
  have h1 : finrank ℂ V = finrank ℂ V' := by
    have e1 := finrank_mul_finrank ℝ ℂ V
    have e2 := finrank_mul_finrank ℝ ℂ V'
    rw [Complex.finrank_real_complex] at e1 e2
    omega
  let g := LinearEquiv.ofFinrankEq V V' h1
  have hI : ∀ v : V, (Complex.I • v : V) = J v := fun v => by
    change p1orcAlg J hJ Complex.I v = _
    rw [p1orcAlg_apply]; simp
  have hI' : ∀ v : V', (Complex.I • v : V') = J' v := fun v => by
    change p1orcAlg J' hJ' Complex.I v = _
    rw [p1orcAlg_apply]; simp
  exact ⟨g.restrictScalars ℝ, fun v => by
    change g (J v) = J' (g v)
    rw [← hI, ← hI', map_smul]⟩

/-- An automorphism acts on `λ(V)` by its determinant. -/
lemma maxPowEquiv_eq_det [FiniteDimensional ℝ V] (f : V ≃ₗ[ℝ] V) (x : maxPow V) :
    maxPowEquiv f x = LinearMap.det (f : V →ₗ[ℝ] V) • x := by
  let u := finBasis ℝ V
  have hw : wedge u rfl ≠ 0 := (wedge_ne_zero_iff rfl).2 u.linearIndependent
  obtain ⟨t, rfl⟩ := Polyfold.exists_smul_eq_of_finrank_eq_one finrank_maxPow hw x
  have e := wedge_eq_det_smul' u (⇑(f : V →ₗ[ℝ] V) ∘ ⇑u) rfl
  rw [Basis.det_comp, Basis.det_self, mul_one] at e
  rw [map_smul, maxPowEquiv_wedge, smul_comm]
  exact congrArg (t • ·) e

/-- An automorphism with positive determinant preserves the rays of `λ(V)`. -/
lemma ray_map_of_det_pos [FiniteDimensional ℝ V] {f : V ≃ₗ[ℝ] V}
    (hf : 0 < LinearMap.det (f : V →ₗ[ℝ] V)) (r : Module.Ray ℝ (maxPow V)) :
    Module.Ray.map (maxPowEquiv f) r = r := by
  induction r using Module.Ray.ind with
  | h v hv =>
    rw [Module.Ray.map_apply, ray_eq_iff, maxPowEquiv_eq_det]
    exact SameRay.sameRay_pos_smul_left _ hf

/-- An automorphism which preserves a ray of `λ(V)` has positive determinant. -/
lemma det_pos_of_ray_map [FiniteDimensional ℝ V] {f : V ≃ₗ[ℝ] V} {r : Module.Ray ℝ (maxPow V)}
    (h : Module.Ray.map (maxPowEquiv f) r = r) : 0 < LinearMap.det (f : V →ₗ[ℝ] V) := by
  induction r using Module.Ray.ind with
  | h v hv =>
    rw [Module.Ray.map_apply, ray_eq_iff, maxPowEquiv_eq_det] at h
    have h0 : LinearMap.det (f : V →ₗ[ℝ] V) ≠ 0 := by
      rw [← LinearEquiv.coe_det]; exact Units.ne_zero _
    exact (sameRay_smul_left_iff_of_ne hv h0).1 h

/-- The complex structure of the quotient by an invariant subspace. -/
def quotJ (J : Module.End ℝ V) (N : Submodule ℝ V) (hN : ∀ v ∈ N, J v ∈ N) : Module.End ℝ (V ⧸ N) :=
  N.mapQ N J hN

lemma quotJ_mk (J : Module.End ℝ V) (N : Submodule ℝ V) (hN : ∀ v ∈ N, J v ∈ N) (v : V) :
    quotJ J N hN (Submodule.Quotient.mk v) = Submodule.Quotient.mk (J v) := rfl

lemma quotJ_sq {J : Module.End ℝ V} (hJ : J * J = -1) (N : Submodule ℝ V)
    (hN : ∀ v ∈ N, J v ∈ N) : quotJ J N hN * quotJ J N hN = -1 := by
  refine LinearMap.ext fun y => ?_
  induction y using Submodule.Quotient.induction_on with
  | H y =>
    rw [Module.End.mul_apply, quotJ_mk, quotJ_mk, p1orc_J_J hJ]; rfl

/-- An invariant subspace has an invariant complement: there is a complex linear projection. -/
lemma exists_projJ [FiniteDimensional ℝ V] {J : Module.End ℝ V} (hJ : J * J = -1)
    (N : Submodule ℝ V) (hN : ∀ v ∈ N, J v ∈ N) :
    ∃ π : V →ₗ[ℝ] V, (∀ v, π v ∈ N) ∧ (∀ v ∈ N, π v = v) ∧ ∀ v, π (J v) = J (π v) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl N
  let π₀ := N.subtype ∘ₗ N.projectionOnto W hW
  have h1 : ∀ v, π₀ v ∈ N := fun v => (N.projectionOnto W hW v).2
  have h2 : ∀ v ∈ N, π₀ v = v := fun v hv =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hW ⟨v, hv⟩)
  refine ⟨(1 / 2 : ℝ) • (π₀ - J * π₀ * J), fun v => ?_, fun v hv => ?_, fun v => ?_⟩
  · exact N.smul_mem _ (N.sub_mem (h1 v) (hN _ (h1 _)))
  · have e : (J * π₀ * J) v = -v := by
      rw [Module.End.mul_apply, Module.End.mul_apply, h2 _ (hN v hv), p1orc_J_J hJ]
    rw [LinearMap.smul_apply, LinearMap.sub_apply, e, h2 v hv]; module
  · simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, map_smul, map_sub,
      p1orc_J_J hJ, map_neg]
    module

/-- **Two complex structures which agree on `N` and induce the same orientation of `V / N` induce the
same orientation of `V`.** -/
theorem p1orcRay_eq_of_quotient [FiniteDimensional ℝ V] {J J' : Module.End ℝ V} (hJ : J * J = -1)
    (hJ' : J' * J' = -1) {N : Submodule ℝ V} (hN : ∀ v ∈ N, J v ∈ N) (hN' : ∀ v ∈ N, J' v ∈ N)
    (h : ∀ v ∈ N, J v = J' v)
    (hq : p1orcRay (quotJ J N hN) (quotJ_sq hJ N hN) = p1orcRay (quotJ J' N hN') (quotJ_sq hJ' N hN')) :
    p1orcRay J hJ = p1orcRay J' hJ' := by
  obtain ⟨π, h1, h2, h3⟩ := exists_projJ hJ N hN
  obtain ⟨π', h1', h2', h3'⟩ := exists_projJ hJ' N hN'
  obtain ⟨g, hg⟩ := exists_complexEquiv (quotJ_sq hJ N hN) (quotJ_sq hJ' N hN') rfl
  -- the section of `V → V / N` with values in `ker π'`
  let s' : V ⧸ N →ₗ[ℝ] V := N.liftQ (LinearMap.id - π') fun v hv => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, h2' v hv, sub_self]
  have hs' : ∀ v, s' (Submodule.Quotient.mk v) = v - π' v := fun v => rfl
  have hsq : ∀ y, (Submodule.Quotient.mk (s' y) : V ⧸ N) = y := fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H v =>
      rw [hs', Submodule.Quotient.eq]
      simpa using N.neg_mem (h1' v)
  have hsJ : ∀ y, s' (quotJ J' N hN' y) = J' (s' y) := fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H v => rw [quotJ_mk, hs', hs', h3', map_sub]
  let f : V →ₗ[ℝ] V := π + s' ∘ₗ (g : V ⧸ N →ₗ[ℝ] V ⧸ N) ∘ₗ N.mkQ
  have hf : ∀ v, f v = π v + s' (g (Submodule.Quotient.mk v)) := fun v => rfl
  have hfN : ∀ v ∈ N, f v = v := fun v hv => by
    rw [hf, h2 v hv, (Submodule.Quotient.mk_eq_zero N).2 hv, map_zero, map_zero, add_zero]
  have hfq : ∀ v, (Submodule.Quotient.mk (f v) : V ⧸ N) = g (Submodule.Quotient.mk v) := fun v => by
    rw [hf, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero N).2 (h1 v), zero_add, hsq]
  have hfJ : ∀ v, f (J v) = J' (f v) := fun v => by
    rw [hf, hf, h3, h _ (h1 v), map_add]
    congr 1
    rw [← hsJ, ← hg]; rfl
  have hinj : Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h4 := hfq v
    rw [hv, Submodule.Quotient.mk_zero] at h4
    have h5 : v ∈ N := (Submodule.Quotient.mk_eq_zero N).1 (g.injective (by rw [← h4, map_zero]))
    rw [← hfN v h5, hv]
  let e : V ≃ₗ[ℝ] V := LinearEquiv.ofInjectiveEndo f hinj
  have he : ((e : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) = f := rfl
  have hle : N ≤ N.comap f := fun v hv => by
    rw [Submodule.mem_comap, hfN v hv]; exact hv
  have hdet : 0 < LinearMap.det f := by
    rw [LinearMap.det_eq_det_mul_det N f hle]
    have e1 : f.restrict hle = LinearMap.id := LinearMap.ext fun v => Subtype.ext (hfN v v.2)
    have e2 : N.mapQ N f hle = (g : V ⧸ N →ₗ[ℝ] V ⧸ N) := LinearMap.ext fun y => by
      induction y using Submodule.Quotient.induction_on with
      | H v => exact hfq v
    rw [e1, e2, LinearMap.det_id, one_mul]
    refine det_pos_of_ray_map (r := p1orcRay (quotJ J N hN) (quotJ_sq hJ N hN)) ?_
    rw [p1orcRay_map (quotJ_sq hJ N hN) (quotJ_sq hJ' N hN') g hg, hq]
  rw [← p1orcRay_map hJ hJ' e hfJ]
  exact (ray_map_of_det_pos (he ▸ hdet) _).symm

end Finite

/-! ## 2. The determinant line of one operator -/

section Det

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {J J' : Module.End ℝ E} {JF : Module.End ℝ F}

/-- **The complex orientation of `det T` for two complex structures of the source** which agree on a
subspace `Z` with `ker T + Z = E` and induce the same orientation of `E / Z`. -/
theorem p1orcDet_eq_of_quotient (hJ : J * J = -1) (hJ' : J' * J' = -1) (hJF : JF * JF = -1)
    (T : E →ₗ[ℝ] F) (hT : ∀ v, T (J v) = JF (T v)) (hT' : ∀ v, T (J' v) = JF (T v))
    {Z : Submodule ℝ E} (hZ : ∀ v ∈ Z, J v ∈ Z) (hZ' : ∀ v ∈ Z, J' v ∈ Z) (h : ∀ v ∈ Z, J v = J' v)
    (hker : LinearMap.ker T ⊔ Z = ⊤) [FiniteDimensional ℝ (LinearMap.ker T)]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range T)] [FiniteDimensional ℝ (E ⧸ Z)]
    (hq : p1orcRay (quotJ J Z hZ) (quotJ_sq hJ Z hZ) = p1orcRay (quotJ J' Z hZ') (quotJ_sq hJ' Z hZ')) :
    p1orcDet T hT hJ hJF = p1orcDet T hT' hJ' hJF := by
  let N : Submodule ℝ (LinearMap.ker T) := Z.comap (LinearMap.ker T).subtype
  have hN : ∀ v ∈ N, p1orcKerJ T hT v ∈ N := fun v hv => hZ _ hv
  have hN' : ∀ v ∈ N, p1orcKerJ T hT' v ∈ N := fun v hv => hZ' _ hv
  -- `ker T / (ker T ∩ Z) = E / Z`
  let φ : (LinearMap.ker T ⧸ N) →ₗ[ℝ] E ⧸ Z := N.mapQ Z (LinearMap.ker T).subtype le_rfl
  have hφ : Bijective φ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      induction y using Submodule.Quotient.induction_on with
      | H v => exact (Submodule.Quotient.mk_eq_zero N).2 ((Submodule.Quotient.mk_eq_zero Z).1 hy)
    · intro y
      induction y using Submodule.Quotient.induction_on with
      | H v =>
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hker ▸ Submodule.mem_top (x := v))
        refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
        change (Submodule.Quotient.mk a : E ⧸ Z) = _
        rw [Submodule.Quotient.eq]
        simpa using Z.neg_mem hb
  let Φ : (LinearMap.ker T ⧸ N) ≃ₗ[ℝ] E ⧸ Z := LinearEquiv.ofBijective φ hφ
  have hΦ : ∀ y, Φ (quotJ (p1orcKerJ T hT) N hN y) = quotJ J Z hZ (Φ y) := fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H v => rfl
  have hΦ' : ∀ y, Φ (quotJ (p1orcKerJ T hT') N hN' y) = quotJ J' Z hZ' (Φ y) := fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H v => rfl
  have hK : p1orcRay (p1orcKerJ T hT) (p1orcKerJ_sq T hT hJ) =
      p1orcRay (p1orcKerJ T hT') (p1orcKerJ_sq T hT' hJ') := by
    refine p1orcRay_eq_of_quotient _ _ hN hN' (fun v hv => Subtype.ext (h _ hv)) ?_
    refine Module.Ray.map (maxPowEquiv Φ) |>.injective ?_
    rw [p1orcRay_map _ (quotJ_sq hJ Z hZ) Φ hΦ, p1orcRay_map _ (quotJ_sq hJ' Z hZ') Φ hΦ', hq]
  rw [p1orcDet, p1orcDet]
  congr 3

end Det

/-! ## 3. Operators with finite-dimensional range -/

section Range

/-- **An operator with finite-dimensional range in the smooth vectors is an sc⁺-operator.** -/
theorem exists_scPlus_of_finite_range {E F : ScBanach} (a : E 0 →L[ℝ] F 0) (W : Submodule ℝ (F 0))
    [FiniteDimensional ℝ W] (hW : W ≤ F.smooth) (ha : ∀ v, a v ∈ W) :
    ∃ S : ScPlus E F, ∀ v, S.toScOperator 0 v = a v := by
  have hinj : ∀ m, Injective (F.toBase m : F m →ₗ[ℝ] F 0) := fun m => F.toBase_injective m
  -- the lift of `W` to the level `m`
  have hr : ∀ m, W ≤ LinearMap.range (F.toBase m : F m →ₗ[ℝ] F 0) := fun m w hw =>
    F.mem_smooth_iff.1 (hW hw) m
  let ℓ : ∀ m, W →ₗ[ℝ] F m := fun m =>
    (LinearEquiv.ofInjective _ (hinj m)).symm.toLinearMap ∘ₗ Submodule.inclusion (hr m)
  have hℓ : ∀ m (w : W), F.toBase m (ℓ m w) = w := fun m w =>
    congrArg Subtype.val ((LinearEquiv.ofInjective _ (hinj m)).apply_symm_apply
      (Submodule.inclusion (hr m) w))
  let a' : E 0 →L[ℝ] W := a.codRestrict W ha
  refine ⟨⟨fun m => (LinearMap.toContinuousLinearMap (ℓ (m + 1))).comp (a'.comp (E.toBase m)),
    fun m x => ?_⟩, fun v => ?_⟩
  · refine F.toBase_injective (m + 1) ?_
    refine (hℓ (m + 2) _).trans (Eq.trans ?_ (hℓ (m + 1) _).symm)
    rfl
  · exact hℓ 1 (a' v)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {x : X} (p : ChartPoint B x)

/-- The same for the operators `T_xX → Y_x` read in a chart. -/
theorem isScPlusOp_of_finite_range (hx : x ∈ PX.smoothSet) {a : ↥p.T →L[ℝ] ↥p.K}
    (W : Submodule ℝ ↥p.K) [FiniteDimensional ℝ W] (hW : ∀ w ∈ W, (w : p.c.F 0) ∈ p.c.F.smooth)
    (ha : ∀ v, a v ∈ W) : p.IsScPlusOp a := by
  have hT := p.isScSubspace_T hx
  have hK := p.isScSubspace_K hx
  let eT : (p.c.φ.model.E.ofSubspace hT) 0 ≃L[ℝ] ↥p.T := p.c.φ.model.E.levelSubZeroEquiv p.T
  let eK : (p.c.F.ofSubspace hK) 0 ≃L[ℝ] ↥p.K := p.c.F.levelSubZeroEquiv p.K
  let W' : Submodule ℝ ((p.c.F.ofSubspace hK) 0) := W.map (eK.symm : ↥p.K →ₗ[ℝ] _)
  have : FiniteDimensional ℝ W' := inferInstance
  have hW' : W' ≤ (p.c.F.ofSubspace hK).smooth := by
    rintro _ ⟨w, hw, rfl⟩
    refine (ScScale.mem_smooth_iff _).2 fun m => ?_
    obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 (hW w hw) m
    refine ⟨⟨y, ?_⟩, Subtype.ext ?_⟩
    · rw [ScBanach.mem_levelSub, hy]; exact w.2
    · exact (ScBanach.ofSubspaceScale_coe_toBase _ hK.isClosed m _).trans hy
  obtain ⟨S, hS⟩ := exists_scPlus_of_finite_range (E := p.c.φ.model.E.ofSubspace hT)
    (F := p.c.F.ofSubspace hK) ((eK.symm : ↥p.K →L[ℝ] _).comp (a.comp (eT : _ →L[ℝ] ↥p.T))) W' hW'
    fun v => ⟨_, ha _, rfl⟩
  exact ⟨hT, hK, S, fun v => congrArg Subtype.val (hS v)⟩

/-- **The members of `Lin(f, x)` map smooth vectors to smooth vectors.** -/
theorem mem_smooth_of_mem_linSet (hf : B.IsScFredholmSection f) {L : ↥p.T →L[ℝ] ↥p.K}
    (hL : L ∈ p.linSet f) {v : ↥p.T} (hv : (v : p.c.φ.model.E 0) ∈ p.c.φ.model.E.smooth) :
    (L v : p.c.F 0) ∈ p.c.F.smooth := by
  obtain ⟨hT, hK, S, h0, -, -⟩ := p.exists_isScFredholm_of_mem_linSet hf hL
  refine (ScScale.mem_smooth_iff _).2 fun m => ?_
  obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 hv m
  let y' : (p.c.φ.model.E.ofSubspace hT) m := ⟨y, by rw [ScBanach.mem_levelSub, hy]; exact v.2⟩
  have h1 : (p.c.φ.model.E.ofSubspace hT).toBase m y' = ⟨v.1, v.2⟩ :=
    Subtype.ext ((ScBanach.ofSubspaceScale_coe_toBase _ hT.isClosed m y').trans hy)
  refine ⟨(S m y').1, ?_⟩
  have h2 := congrArg Subtype.val (S.toBase_comm m y')
  rw [h1] at h2
  exact ((ScBanach.ofSubspaceScale_coe_toBase _ hK.isClosed m (S m y')).symm.trans h2).trans (h0 _)

end Range

/-! ## 4. The orientation of `DET(f, x)` -/

section Projection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **An invariant finite-dimensional space.**  Let `J`, `J'` be complex structures of `E` which agree on
an invariant subspace `Z`, and `R` a finite-dimensional subspace with `R + Z = E`.  There are a
finite-dimensional subspace `Y ⊇ R` which is invariant under `J` and `J'` and a bounded projection onto
`Y` which commutes with `J`.  `Y` is spanned by the vectors obtained from `R` by applying `J`, `J'`. -/
theorem exists_complexProjection {J J' : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v)
    (hJ' : ∀ v, J' (J' v) = -v) {Z : Submodule ℝ E} (hZ : ∀ v ∈ Z, J v ∈ Z) (hZ' : ∀ v ∈ Z, J' v ∈ Z)
    (h : ∀ v ∈ Z, J v = J' v) (R : Submodule ℝ E) [FiniteDimensional ℝ R] (hR : R ⊔ Z = ⊤)
    {S : Submodule ℝ E} (hRS : R ≤ S) (hS : ∀ v ∈ S, J v ∈ S) (hS' : ∀ v ∈ S, J' v ∈ S) :
    ∃ (Y : Submodule ℝ E) (π : E →L[ℝ] E), FiniteDimensional ℝ Y ∧ R ≤ Y ∧ Y ≤ S ∧
      (∀ v ∈ Y, J v ∈ Y) ∧ (∀ v ∈ Y, J' v ∈ Y) ∧ (∀ v, π v ∈ Y) ∧ (∀ v ∈ Y, π v = v) ∧
      ∀ v, π (J v) = J (π v) := by
  let Y₀ : Submodule ℝ E := R ⊔ R.map (J : E →ₗ[ℝ] E)
  let Y : Submodule ℝ E := Y₀ ⊔ Y₀.map (J' : E →ₗ[ℝ] E)
  have hY0 : FiniteDimensional ℝ Y₀ := inferInstance
  have hY : FiniteDimensional ℝ Y := inferInstance
  have hRY₀ : R ≤ Y₀ := le_sup_left
  have hY₀Y : Y₀ ≤ Y := le_sup_left
  have hJR : ∀ v ∈ R, J v ∈ Y₀ := fun v hv => Submodule.mem_sup_right ⟨v, hv, rfl⟩
  have hJY₀ : ∀ v ∈ Y₀, J v ∈ Y₀ := fun v hv => by
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    refine Y₀.add_mem (hJR a ha) ?_
    change J (J b) ∈ Y₀
    rw [hJ]; exact Y₀.neg_mem (hRY₀ hb)
  have hJ'Y₀ : ∀ v ∈ Y₀, J' v ∈ Y := fun v hv => Submodule.mem_sup_right ⟨v, hv, rfl⟩
  have hJ'Y : ∀ v ∈ Y, J' v ∈ Y := fun v hv => by
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    refine Y.add_mem (hJ'Y₀ a ha) ?_
    change J' (J' b) ∈ Y
    rw [hJ']; exact Y.neg_mem (hY₀Y hb)
  have hJY : ∀ v ∈ Y, J v ∈ Y := fun v hv => by
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    refine Y.add_mem (hY₀Y (hJY₀ a ha)) ?_
    change J (J' b) ∈ Y
    obtain ⟨r, hr, z, hz, e⟩ := Submodule.mem_sup.1 (hR ▸ Submodule.mem_top (x := J' b))
    have e1 : J (J' b) = J r - b - J' r := by
      have e2 : z = J' b - r := by rw [← e]; abel
      rw [← e, map_add, h z hz, e2, map_sub, hJ']; abel
    rw [e1]
    exact Y.sub_mem (Y.sub_mem (hY₀Y (hJR r hr)) (hY₀Y hb)) (hJ'Y₀ r (hRY₀ hr))
  have hSY : Y ≤ S := by
    have h1 : Y₀ ≤ S := sup_le hRS (Submodule.map_le_iff_le_comap.2 fun v hv => hS v (hRS hv))
    exact sup_le h1 (Submodule.map_le_iff_le_comap.2 fun v hv => hS' v (h1 hv))
  obtain ⟨q, hq⟩ := Submodule.ClosedComplemented.of_finiteDimensional Y
  let π₀ : E →L[ℝ] E := Y.subtypeL.comp q
  have h1 : ∀ v, π₀ v ∈ Y := fun v => (q v).2
  have h2 : ∀ v ∈ Y, π₀ v = v := fun v hv => congrArg Subtype.val (hq ⟨v, hv⟩)
  refine ⟨Y, (1 / 2 : ℝ) • (π₀ - J.comp (π₀.comp J)), hY, hRY₀.trans hY₀Y, hSY, hJY, hJ'Y,
    fun v => ?_, fun v hv => ?_, fun v => ?_⟩
  · exact Y.smul_mem _ (Y.sub_mem (h1 v) (hJY _ (h1 _)))
  · simp only [_root_.smul_apply, _root_.sub_apply,
      ContinuousLinearMap.comp_apply, h2 _ (hJY v hv), h2 v hv, hJ]
    module
  · simp only [_root_.smul_apply, _root_.sub_apply,
      ContinuousLinearMap.comp_apply, map_smul, map_sub, hJ, map_neg]
    module

end Projection

section Point

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {x : X} (p : ChartPoint B x)

/-- The smooth vectors of `T_xX`. -/
def smoothT : Submodule ℝ ↥p.T := p.c.φ.model.E.smooth.comap p.T.subtype

variable {JT JT' : ↥p.T →L[ℝ] ↥p.T} {JK : ↥p.K →L[ℝ] ↥p.K} (hf : B.IsScFredholmSection f)
  (hJT : ∀ v, JT (JT v) = -v) (hJT' : ∀ v, JT' (JT' v) = -v) (hJK : ∀ k, JK (JK k) = -k)

include hf in
/-- **A common complex linear member.**  If `J_T`, `J_T'` agree on an invariant subspace `Z` which has a
finite-dimensional complement of smooth vectors, and `Lin(f, x)` has a member which is complex linear for
`J_T`, then it has a member `D` which is complex linear for both, with `ker D + Z = T`. -/
theorem exists_common_complex (hx : x ∈ PX.smoothSet) (hJT : ∀ v, JT (JT v) = -v)
    (hJT' : ∀ v, JT' (JT' v) = -v) {Z : Submodule ℝ ↥p.T} (hZ : ∀ v ∈ Z, JT v ∈ Z)
    (hZ' : ∀ v ∈ Z, JT' v ∈ Z) (hZZ : ∀ v ∈ Z, JT v = JT' v)
    (hs : ∀ v ∈ smoothT p, JT v ∈ smoothT p) (hs' : ∀ v ∈ smoothT p, JT' v ∈ smoothT p)
    (R : Submodule ℝ ↥p.T) [FiniteDimensional ℝ R] (hRs : R ≤ smoothT p) (hR : R ⊔ Z = ⊤)
    (h : ∃ D ∈ p.linSet f, ∀ v, D (JT v) = JK (D v)) :
    ∃ D ∈ p.linSet f, (∀ v, D (JT v) = JK (D v)) ∧ (∀ v, D (JT' v) = JK (D v)) ∧
      LinearMap.ker (D : ↥p.T →ₗ[ℝ] ↥p.K) ⊔ Z = ⊤ := by
  obtain ⟨D₀, hD₀, hc⟩ := h
  obtain ⟨Y, π, hY, hRY, hYs, hY1, hY2, h1, h2, h3⟩ :=
    exists_complexProjection hJT hJT' hZ hZ' hZZ R hR hRs hs hs'
  have hYZ : ∀ v : ↥p.T, ∃ y ∈ Y, ∃ z ∈ Z, y + z = v := fun v => by
    obtain ⟨r, hr, z, hz, e⟩ := Submodule.mem_sup.1 (hR ▸ Submodule.mem_top (x := v))
    exact ⟨r, hRY hr, z, hz, e⟩
  let D : ↥p.T →L[ℝ] ↥p.K := D₀ + (-1 : ℝ) • D₀.comp π
  have hDa : ∀ v, D v = D₀ (v - π v) := fun v => by
    simp only [D, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    module
  have hD0 : ∀ y ∈ Y, D y = 0 := fun y hy => by rw [hDa, h2 y hy, sub_self, map_zero]
  have hDJ : ∀ v, D (JT v) = JK (D v) := fun v => by
    rw [hDa, hDa, h3, ← map_sub, hc]
  have hplus : p.IsScPlusOp (D₀.comp π) := by
    refine isScPlusOp_of_finite_range p hx (Y.map (D₀ : ↥p.T →ₗ[ℝ] ↥p.K)) ?_ fun v => ⟨_, h1 v, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact mem_smooth_of_mem_linSet p hf hD₀ (hYs hy)
  refine ⟨D, p1oh_mem_linSet_add p hD₀ (hplus.smul _), hDJ, fun v => ?_, ?_⟩
  · obtain ⟨y, hy, z, hz, rfl⟩ := hYZ v
    rw [map_add, map_add, map_add, map_add, hD0 y hy, hD0 _ (hY2 y hy), ← hZZ z hz, hDJ, map_zero]
  · refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := hYZ v
    exact Submodule.add_mem_sup (LinearMap.mem_ker.2 (hD0 y hy)) hz

/-- The complex structure on `T_xX / Z`. -/
abbrev quotT (JT : ↥p.T →L[ℝ] ↥p.T) (Z : Submodule ℝ ↥p.T) (hZ : ∀ v ∈ Z, JT v ∈ Z) :
    Module.End ℝ (↥p.T ⧸ Z) := quotJ (JT : ↥p.T →ₗ[ℝ] ↥p.T) Z hZ

/-- **The complex orientation of `DET(f, x)` depends only on the complex structure of a subspace `Z` of
finite codimension and on the orientation of `T_xX / Z`.** -/
theorem p1ohOr_eq_of_quotient (hx : x ∈ PX.smoothSet) {Z : Submodule ℝ ↥p.T}
    (hZ : ∀ v ∈ Z, JT v ∈ Z) (hZ' : ∀ v ∈ Z, JT' v ∈ Z) (hZZ : ∀ v ∈ Z, JT v = JT' v)
    (hs : ∀ v ∈ smoothT p, JT v ∈ smoothT p) (hs' : ∀ v ∈ smoothT p, JT' v ∈ smoothT p)
    (R : Submodule ℝ ↥p.T) [FiniteDimensional ℝ R] (hRs : R ≤ smoothT p) (hR : R ⊔ Z = ⊤)
    [FiniteDimensional ℝ (↥p.T ⧸ Z)]
    (hq : p1orcRay (quotT p JT Z hZ) (quotJ_sq (p1ord_sq hJT) Z hZ) =
      p1orcRay (quotT p JT' Z hZ') (quotJ_sq (p1ord_sq hJT') Z hZ'))
    (h : ∃ D ∈ p.linSet f, ∀ v, D (JT v) = JK (D v))
    (h' : ∃ D ∈ p.linSet f, ∀ v, D (JT' v) = JK (D v)) :
    p1ohOr p hf hJT hJK h = p1ohOr p hf hJT' hJK h' := by
  obtain ⟨D, hD, hc, hc', hk⟩ := exists_common_complex p hf hx hJT hJT' hZ hZ' hZZ hs hs' R hRs hR h
  refine (p1ohOr_eq_iff p hf hJT' hJK h' hD hc' _).2 ?_
  rw [p1ohOr_apply p hf hJT hJK h hD hc]
  have h1 := p.isFredholm_of_mem_linSet hf D hD
  have := h1.finite_ker
  have : FiniteDimensional ℝ (↥p.K ⧸ LinearMap.range (D : ↥p.T →ₗ[ℝ] ↥p.K)) := h1.finite_coker
  exact p1orcDet_eq_of_quotient (p1ord_sq hJT) (p1ord_sq hJT') (p1ord_sq hJK)
    (D : ↥p.T →ₗ[ℝ] ↥p.K) hc hc' hZ hZ' hZZ hk hq

/-! ## 5. Conjugations which are complex linear on a subspace -/

/-- The complex structure `A J_T A⁻¹`. -/
def conjJ {T T' : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup T']
    [NormedSpace ℝ T'] (A : T ≃L[ℝ] T') (J : T →L[ℝ] T) : T' →L[ℝ] T' :=
  (A : T →L[ℝ] T').comp (J.comp (A.symm : T' →L[ℝ] T))

lemma conjJ_apply {T T' : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup T']
    [NormedSpace ℝ T'] (A : T ≃L[ℝ] T') (J : T →L[ℝ] T) (v : T) : conjJ A J (A v) = A (J v) := by
  simp [conjJ]

/-- The map `T / Z → T' / Z'` induced by an isomorphism `A` with `A(Z) = Z'`. -/
def quotMap {T T' : Type*} [AddCommGroup T] [Module ℝ T] [AddCommGroup T'] [Module ℝ T']
    (A : T ≃ₗ[ℝ] T') {Z : Submodule ℝ T} {Z' : Submodule ℝ T'}
    (h : Z.map (A : T →ₗ[ℝ] T') = Z') : (T ⧸ Z) ≃ₗ[ℝ] T' ⧸ Z' := Submodule.Quotient.equiv Z Z' A h

lemma quotMap_mk {T T' : Type*} [AddCommGroup T] [Module ℝ T] [AddCommGroup T'] [Module ℝ T']
    (A : T ≃ₗ[ℝ] T') {Z : Submodule ℝ T} {Z' : Submodule ℝ T'}
    (h : Z.map (A : T →ₗ[ℝ] T') = Z') (v : T) :
    quotMap A h (Submodule.Quotient.mk v) = Submodule.Quotient.mk (A v) := rfl

/-- **Conjugations which are complex linear on a subspace of finite codimension.**  Let `(A, Γ)` be a
conjugation of `Lin(f, x')` into `Lin(f, x)`, with `Γ` complex linear, `A` complex linear on the
invariant subspace `Z ⊆ T_xX` and preserving smooth vectors.  If the map `T / Z → T' / A(Z)` carries the
orientation given by `J_T` to the one given by `J_T'`, the conjugation carries the complex orientation of
`DET(f, x)` to that of `DET(f, x')`. -/
theorem p1ohOr_conj_of_quotient {x' : X} (hx' : x' ∈ PX.smoothSet) (p' : ChartPoint B x')
    {JU : ↥p'.T →L[ℝ] ↥p'.T} {JK' : ↥p'.K →L[ℝ] ↥p'.K} (hJU : ∀ v, JU (JU v) = -v)
    (hJK' : ∀ k, JK' (JK' k) = -k) {A : ↥p.T ≃L[ℝ] ↥p'.T} {Γ : ↥p.K ≃L[ℝ] ↥p'.K}
    (hΓ : ∀ k, Γ (JK k) = JK' (Γ k))
    (hmem : ∀ S' ∈ p'.linSet f, ((Γ.symm : ↥p'.K →L[ℝ] ↥p.K) ∘L S' ∘L (A : ↥p.T →L[ℝ] ↥p'.T)) ∈
      p.linSet f)
    (hmem' : ∀ S ∈ p.linSet f, ((Γ : ↥p.K →L[ℝ] ↥p'.K) ∘L S ∘L (A.symm : ↥p'.T →L[ℝ] ↥p.T)) ∈
      p'.linSet f)
    {Z : Submodule ℝ ↥p.T} {Z' : Submodule ℝ ↥p'.T}
    (hAZ : Z.map (A.toLinearEquiv : ↥p.T →ₗ[ℝ] ↥p'.T) = Z')
    (hZ : ∀ v ∈ Z, JT v ∈ Z) (hZ' : ∀ v ∈ Z', JU v ∈ Z') (hA : ∀ v ∈ Z, A (JT v) = JU (A v))
    (hs : ∀ v ∈ smoothT p, JT v ∈ smoothT p) (hs' : ∀ v ∈ smoothT p', JU v ∈ smoothT p')
    (hAs : ∀ v, A v ∈ smoothT p' ↔ v ∈ smoothT p)
    (R : Submodule ℝ ↥p'.T) [FiniteDimensional ℝ R] (hRs : R ≤ smoothT p') (hR : R ⊔ Z' = ⊤)
    [FiniteDimensional ℝ (↥p.T ⧸ Z)] [FiniteDimensional ℝ (↥p'.T ⧸ Z')]
    (hq : Module.Ray.map (maxPowEquiv (quotMap A.toLinearEquiv hAZ))
        (p1orcRay (quotT p JT Z hZ) (quotJ_sq (p1ord_sq hJT) Z hZ)) =
      p1orcRay (quotT p' JU Z' hZ') (quotJ_sq (p1ord_sq hJU) Z' hZ'))
    (h : ∃ D ∈ p.linSet f, ∀ v, D (JT v) = JK (D v))
    (h' : ∃ D ∈ p'.linSet f, ∀ v, D (JU v) = JK' (D v)) :
    (p1ohOr p hf hJT hJK h).conj (hC' := p'.isFredholm_of_mem_linSet hf) A Γ hmem =
      p1ohOr p' hf hJU hJK' h' := by
  have hsurj : ∀ w : ↥p'.T, ∃ v, A v = w := A.surjective
  have hJ1 : ∀ w, conjJ A JT (conjJ A JT w) = -w := fun w => by
    obtain ⟨v, rfl⟩ := hsurj w
    rw [conjJ_apply, conjJ_apply, hJT, map_neg]
  have hZ1 : ∀ w ∈ Z', conjJ A JT w ∈ Z' := by
    subst hAZ
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨JT v, hZ v hv, (conjJ_apply A JT v).symm⟩
  have hZZ : ∀ w ∈ Z', conjJ A JT w = JU w := by
    subst hAZ
    rintro _ ⟨v, hv, rfl⟩
    exact (conjJ_apply A JT v).trans (hA v hv)
  have h1 : ∃ D ∈ p'.linSet f, ∀ w, D (conjJ A JT w) = JK' (D w) := by
    obtain ⟨D, hD, hc⟩ := h
    refine ⟨_, hmem' D hD, fun w => ?_⟩
    obtain ⟨v, rfl⟩ := hsurj w
    simp only [conjJ_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, hc, hΓ]
  rw [p1ohOr_conj p hf hJT hJK p' hJ1 hJK' (fun v => (conjJ_apply A JT v).symm) hΓ hmem h h1]
  refine p1ohOr_eq_of_quotient p' hf hJ1 hJU hJK' hx' hZ1 hZ' hZZ (fun w hw => ?_) hs' R hRs hR ?_ h1 h'
  · obtain ⟨v, rfl⟩ := hsurj w
    rw [conjJ_apply]
    exact (hAs _).2 (hs v ((hAs v).1 hw))
  · rw [← hq]
    refine (p1orcRay_map (quotJ_sq (p1ord_sq hJT) Z hZ) (quotJ_sq (p1ord_sq hJ1) Z' hZ1)
      (quotMap A.toLinearEquiv hAZ) fun y => ?_).symm
    induction y using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (conjJ_apply A JT v).symm

end Point

end GWMemoir.General
