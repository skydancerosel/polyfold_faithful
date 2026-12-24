import GWMemoir.General.OrientationField
import GWMemoir.P1OrSm4Gen
import GWMemoir.P1Ori27
import GWMemoir.G3C3
import GWMemoir.TorusInvariantPert
import Polyfold.Chapter12.LocalOrientationComparisonEp
import Polyfold.Chapter18.PerturbationOrientedSupport

/-!
# The kernel of the linearization at a zero as an oriented vector space

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017),
Theorem 1.12; 2021 book, Definitions 6.6.12 and 12.5.4, Theorems 6.6.18 and 15.4.1.

Let `f` be an sc-Fredholm section functor of a strong bundle over an ep-groupoid, `o` an invariant orientation of `f`, and `y` a
zero at which `f'(y)` is onto.  An isomorphism `e : V ≅ ker f'(y)`, read in a chart, and a ray `ρ` of `λ(V)` describe the kernel
as an oriented vector space.

* **`ComplexField.tangentOr_eq`**: if `f'(y)` is complex linear and `o` is the complex orientation at `y`, the orientation of the
  kernel is the complex one;
* `morPt`: the chart point at the target of a morphism which belongs to a chart point at the source; `isLinSurjAt_of_mor`,
  `linKer_morPt`, **`tangentOr_morPt`**: surjectivity, the kernel and its orientation at the target;
* `HasKernelFrame`: a map `ℓ` from the tangent vectors at `y` to `V` is on the kernel the inverse of an isomorphism `e` which maps `ρ` to the
  orientation given by `o`; `HasKernelFrame.of_mor`; **`HasKernelFrame.isPos_iff`**, `HasKernelFrame.bijOn`: the positive frames of the sheets of
  the solution set for the trivial multisection, and its tangent space;
* **`isInGeneralPosition_zeroMultisection`**: general position over a base without boundary.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module TopologicalSpace
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint Polyfold.SBLocalization
open Polyfold.MPolyfold Polyfold.EpGroupoid Polyfold.Linearization15 Polyfold.EpStrongBundle

noncomputable section

namespace GWMemoir.General

open GWMemoir

universe u v

section Chart

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {f : X → Y}

/-- The rays of the top exterior powers under a composite of isomorphisms. -/
lemma ray_map_maxPow_comp {M N K : Type*} {iM : AddCommGroup M} {mM : Module ℝ M} {iN : AddCommGroup N} {mN : Module ℝ N}
    {iK : AddCommGroup K} {mK : Module ℝ K} (e₁ : M ≃ₗ[ℝ] N) (e₂ : N ≃ₗ[ℝ] K) (e₃ : M ≃ₗ[ℝ] K) (h : ∀ w, e₂ (e₁ w) = e₃ w) {ρ : Module.Ray ℝ (maxPow M)}
    {ρ' : Module.Ray ℝ (maxPow N)} (hρ : ρ' = Module.Ray.map (maxPowEquiv e₁) ρ) :
    Module.Ray.map (maxPowEquiv e₂) ρ' = Module.Ray.map (maxPowEquiv e₃) ρ := by
  obtain rfl : e₁.trans e₂ = e₃ := LinearEquiv.ext h
  subst hρ
  rw [ray_map_map, ← maxPowEquiv_trans]

/-- A frame `u` of `N`, and the frame `w` of `V` with `e(w) = u`: the wedges span corresponding rays. -/
lemma ray_wedge_iff {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {iW : AddCommGroup W} {mW : Module ℝ W}
    {N : Submodule ℝ W} (e : V ≃ₗ[ℝ] N) {n : ℕ} (w : Fin n → V) (u : Fin n → W) (hu : ∀ j, u j ∈ N → (e (w j) : W) = u j)
    (hmem : ∀ j, u j ∈ N) (hd : n = finrank ℝ N) {ρ : Module.Ray ℝ (maxPow V)} {ρ' : Module.Ray ℝ (maxPow N)}
    (hρ : ρ' = Module.Ray.map (maxPowEquiv e) ρ) :
    (∃ hne : Polyfold.wedge (fun j => (⟨u j, hmem j⟩ : N)) hd ≠ 0, ρ' = rayOfNeZero ℝ _ hne) ↔
      ∃ (hn : n = finrank ℝ V) (hw : LinearIndependent ℝ w), rayOfNeZero ℝ (Polyfold.wedge w hn) ((wedge_ne_zero_iff _).2 hw) = ρ := by
  have hfin : FiniteDimensional ℝ N := LinearEquiv.finiteDimensional e
  have hk : (fun j => (⟨u j, hmem j⟩ : N)) = e ∘ w := funext fun j => Subtype.ext (hu j (hmem j)).symm
  have hn : n = finrank ℝ V := hd.trans e.finrank_eq.symm
  have hiff : LinearIndependent ℝ (e ∘ w) ↔ LinearIndependent ℝ w :=
    LinearMap.linearIndependent_iff (e : V →ₗ[ℝ] N) (LinearEquiv.ker e)
  rw [hk]
  subst hρ
  constructor
  · rintro ⟨hne, hr⟩
    have hw := hiff.1 ((wedge_ne_zero_iff _).1 hne)
    exact ⟨hn, hw, (Module.Ray.map (maxPowEquiv e)).injective
      ((p1o4_ray_map_wedge e w hn ((wedge_ne_zero_iff _).2 hw) hd hne).trans hr.symm)⟩
  · rintro ⟨_, hw, rfl⟩
    have hne := (wedge_ne_zero_iff hd).2 (hiff.2 hw)
    exact ⟨hne, p1o4_ray_map_wedge e w hn ((wedge_ne_zero_iff _).2 hw) hd hne⟩

/-- **`f'(y)` is onto** if its values in a chart are the whole fibre. -/
theorem isLinSurjAt_of_linZero {y : X} (p : ChartPoint B y) (hf : B.IsScFredholmSection f) (hx : IsZeroAt P f y)
    (h : Surjective (p.linZero hf hx)) : B.IsLinSurjAt f y := by
  refine ⟨p.c, p.isChart, p.mem_source, p.z, p.toBase_z, fun k hk => ?_⟩
  have hkK : k ∈ p.K := by
    refine (mem_rangeS_ρCLM_iff p.c.isRetraction p.mem_O p.mem_U).2 ?_
    rwa [p.toBase_z]
  obtain ⟨v, hv⟩ := h ⟨k, hkK⟩
  exact ⟨v, congrArg Subtype.val hv⟩

/-- **The orientation of the kernel of a complex linear operator `T` which is onto**, read in `N = i(ker T)`: the image of the complex
orientation of `V` under a complex linear isomorphism `V ≅ N`. -/
theorem surjRay_complex {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v)
    {T : E →L[ℝ] F} (h1 : T.IsFredholm) (hS : ∀ v, T (JE v) = JF (T v)) (hTs : Surjective T) (i : E →L[ℝ] W) (hi : Injective i)
    {N : Submodule ℝ W} (hN : (LinearMap.ker (T : E →ₗ[ℝ] F)).map (i : E →ₗ[ℝ] W) = N)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {JV : Module.End ℝ V} (hJV : JV * JV = -1) (e : V ≃ₗ[ℝ] N)
    (he : ∀ (v : V) (w : E), (e v : W) = i w → (e (JV v) : W) = i (JE w)) :
    surjRay hTs i hi hN (p1ohDet hJE hJF h1 hS) = Module.Ray.map (maxPowEquiv e) (p1orcRay JV hJV) := by
  obtain ⟨e', he'⟩ : ∃ e' : V ≃ₗ[ℝ] LinearMap.ker (T : E →ₗ[ℝ] F), ∀ v, (e v : W) = i ((e' v : LinearMap.ker (T : E →ₗ[ℝ] F)) : E) :=
    ⟨e.trans (kerEquivOfMap T i hi hN).symm, fun v =>
      (congrArg Subtype.val ((kerEquivOfMap T i hi hN).apply_symm_apply (e v))).symm⟩
  obtain ⟨n, a, ha⟩ := p1orc_exists_basis hJV
  have hcomm : ∀ v, e' (JV v) = p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F)) (T : E →ₗ[ℝ] F) hS (e' v) :=
    fun v => Subtype.ext (hi ((he' _).symm.trans (he v _ (he' v))))
  have hfin : FiniteDimensional ℝ N := LinearEquiv.finiteDimensional e
  have hb : LinearIndependent ℝ (fun k => e (p1orcRe JV a k)) :=
    (LinearMap.linearIndependent_iff (e : V →ₗ[ℝ] N) (LinearEquiv.ker e)).2 ha.li
  refine (p1ok_surjRay_det hJE hJF h1 hS hTs i hi hN (p1orcBasis_map e' hcomm ha) hb (fun k => ?_)
    (ha.card.trans e.finrank_eq)).trans ?_
  · have h := congrFun (p1orcRe_map (e' : V →ₗ[ℝ] LinearMap.ker (T : E →ₗ[ℝ] F)) hcomm a) k
    exact (he' _).trans (congrArg (fun w : LinearMap.ker (T : E →ₗ[ℝ] F) => i (w : E)) h)
  · rw [p1orcRay_eq hJV ha]
    exact (p1o4_ray_map_wedge e _ ha.card ((wedge_ne_zero_iff _).2 ha.li) _ _).symm

namespace ComplexField

variable {c : StrongBundleChart PX P} {S : Set (c.φ.model.E 0)} (D : ComplexField c f S)

/-- **The orientation of the kernel at a zero with a complex linear linearization which is onto**: if `o` is the complex orientation at
`y`, and `e : V ≅ ker f'(y)` is complex linear for a complex structure `J_V` of `V`, the orientation of `ker f'(y)` given by `o` is the
image of the complex orientation of `V`. -/
theorem tangentOr_eq (hc : B.IsChart c) {y : X} (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet) (hyS : c.φ y ∈ S)
    (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) {o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf x hx}
    (ho : D.IsComplexAt hc hy hs hf hsec hyS o) (hx0 : IsZeroAt P f y) (hL : B.IsLinSurjAt f y)
    (hlin : ∀ v, scDeriv c.U (c.principal f ∘ r c.R) (p1okZ c hy hs) (D.J (p1okZ c hy hs) v) =
      D.I (p1okZ c hy hs) (scDeriv c.U (c.principal f ∘ r c.R) (p1okZ c hy hs) v))
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {JV : Module.End ℝ V} (hJV : JV * JV = -1)
    (e : V ≃ₗ[ℝ] c.linKer f (chartPtOf c hc hy hs).z)
    (he : ∀ v, (e (JV v) : c.φ.model.E 0) = D.J (p1okZ c hy hs) (e v)) :
    (chartPtOf c hc hy hs).tangentOr hf hx0 hL (toChartOr hf hs c hc hy (o y hs)) =
      Module.Ray.map (maxPowEquiv e) (p1orcRay JV hJV) := by
  have hD := (chartPtOf c hc hy hs).linZero_mem_linSet hf hx0
  have hDJ : ∀ v, (chartPtOf c hc hy hs).linZero hf hx0 (D.JT hc hy hs v) =
      D.JK hc hy hs ((chartPtOf c hc hy hs).linZero hf hx0 v) := fun v => Subtype.ext (hlin v.1)
  obtain ⟨hTs, hN, h1⟩ := p1ok_tangentOr (chartPtOf c hc hy hs) hf hx0 hL (toChartOr hf hs c hc hy (o y hs)) hD rfl
  have h2 := (congrArg (fun a : (chartPtOf c hc hy hs).Or f hf => a ⟨_, hD⟩) ho).trans
    (p1ohOr_apply (chartPtOf c hc hy hs) hf (D.JT_sq hc hy hs hyS) (D.JK_sq hc hy hs hyS) (D.ex hc hy hs hf hsec hyS) hD hDJ)
  refine h1.trans ((congrArg (surjRay hTs _ Subtype.val_injective hN) h2).trans ?_)
  exact surjRay_complex (D.JT_sq hc hy hs hyS) (D.JK_sq hc hy hs hyS) ((chartPtOf c hc hy hs).isFredholm_of_mem_linSet hf _ hD) hDJ hTs
    _ Subtype.val_injective hN hJV e fun v w hw => (he v).trans (congrArg (D.J (p1okZ c hy hs)) hw)

end ComplexField

end Chart

/-! ## 2. Morphisms -/

section Mor

variable {A : SEP.{u}} {f : A.Obj → A.W} (hF : A.E.IsScFredholmSectionFunctor f)

/-- **The chart point at the target `y` of a morphism `σ : z → y`** which belongs to a chart point at `z`: the chart is `φ ∘ ϕ` with the local
diffeomorphism `ϕ` of `σ`, defined near `y`. -/
def morPt (σ : A.Mor) {z y : A.Obj} (hz : A.X.src σ = z) (hy : A.X.tgt σ = y) (p : ChartPoint A.B z) : ChartPoint A.B y :=
  (A.E.morIso σ).mpullPt (p.restr (isOpen_srcSet σ) (mem_srcSet hz)) (p.restr_source_subset _ _) (mem_tgtSet hy) (A.E.morIso_ϕ_eq hz hy)

variable (σ : A.Mor) {z y : A.Obj} (hz : A.X.src σ = z) (hy : A.X.tgt σ = y) (p : ChartPoint A.B z)

include hF in
theorem linKer_morPt (hz0 : IsZeroAt A.P f z) :
    p.c.linKer f p.z = (morPt σ hz hy p).c.linKer f (morPt σ hz hy p).z :=
  (p1o4_linKer_restr hF.2 hz0 p (isOpen_srcSet σ) (mem_srcSet hz)).symm.trans
    (p1o4_linKer_mpullPt (A.E.morIso σ) hF.2.isScSmooth (A.E.eqOn_morIso_of_functor hF σ) _ _ _ _)

include hF in
/-- The zeros of a section functor are invariant under the morphisms. -/
theorem isZeroAt_of_mor (hz : A.X.src σ = z) (hy : A.X.tgt σ = y) (hz0 : IsZeroAt A.P f z) : IsZeroAt A.P f y := by
  subst hz hy
  have h1 := A.E.functorial_of_isScFredholmSectionFunctor hF σ
  have h2 := A.E.isFunctorialSection_fiberZero σ
  refine h1.trans (Eq.trans ?_ h2.symm)
  exact congrArg A.E.μ (Subtype.ext (Prod.ext rfl hz0))

include hF in
/-- **If `f'(z)` is onto, then `f'(y)` is onto** for a morphism `z → y`. -/
theorem isLinSurjAt_of_mor (hz : A.X.src σ = z) (hy : A.X.tgt σ = y) (hzs : z ∈ A.X.PObj.smoothSet) (hz0 : IsZeroAt A.P f z)
    (hL : A.B.IsLinSurjAt f z) : A.B.IsLinSurjAt f y := by
  set p := orxPt A.B z hzs
  set p' := p.restr (isOpen_srcSet σ) (mem_srcSet hz)
  have hp := p.restr_source_subset (isOpen_srcSet σ) (mem_srcSet hz)
  have ha := mem_tgtSet hy
  have hϕ := A.E.morIso_ϕ_eq hz hy
  have hy0 : IsZeroAt A.P f y := isZeroAt_of_mor hF σ hz hy hz0
  refine isLinSurjAt_of_linZero ((A.E.morIso σ).mpullPt p' hp ha hϕ) hF.2 hy0 fun k => ?_
  obtain ⟨k', rfl⟩ := ((A.E.morIso σ).mcastK p' hp ha hϕ).surjective k
  obtain ⟨v, rfl⟩ := p'.linZero_surjective hF.2 hz0 hL k'
  refine ⟨(A.E.morIso σ).mcastT p' hp ha hϕ v, Subtype.ext ?_⟩
  change scDeriv p'.c.U (((A.E.morIso σ).transportChart p'.c hp).principal f ∘ r p'.c.R) p'.z v =
    scDeriv p'.c.U (p'.c.principal f ∘ r p'.c.R) p'.z v
  have h := scDeriv_congr p'.c.relOpen.isScDomain (hF.2.isScSmooth.isSc1_principal_comp_r p'.isChart)
    (f' := ((A.E.morIso σ).transportChart p'.c hp).principal f ∘ r p'.c.R)
    (fun u hu => ((A.E.morIso σ).principal_transportChart p'.c hp (A.E.eqOn_morIso_of_functor hF σ) hF.2.isScSmooth.1
      (p'.c.r_mem_O hu)).symm) p'.mem_U
  exact congrArg (fun T => T (v : p'.c.φ.model.E 0)) h

/-- **The orientation of the kernel at the target of a morphism**, for an invariant orientation. -/
theorem tangentOr_morPt (hsec : A.B.HasScPlusSectionsThrough) {o : ∀ x (hx : x ∈ A.X.PObj.smoothSet), Orx f hF.2 x hx}
    (ho : A.E.IsOrInvariant hF hsec o) (hzs : z ∈ A.X.PObj.smoothSet) (hys : y ∈ A.X.PObj.smoothSet)
    (hz0 : IsZeroAt A.P f z) (hLz : A.B.IsLinSurjAt f z) (hy0 : IsZeroAt A.P f y) (hLy : A.B.IsLinSurjAt f y) :
    (morPt σ hz hy p).tangentOr hF.2 hy0 hLy ((orxPt A.B y hys).orTransfer (morPt σ hz hy p) hF.2 hys (o y hys)) =
      Module.Ray.map (maxPowEquiv (LinearEquiv.ofEq _ _ (linKer_morPt hF σ hz hy p hz0)))
        (p.tangentOr hF.2 hz0 hLz ((orxPt A.B z hzs).orTransfer p hF.2 hzs (o z hzs))) := by
  set p' := p.restr (isOpen_srcSet σ) (mem_srcSet hz)
  have h1 : o y hys = _ := (ho σ hz hy hzs hys).symm.trans
    (DFunLike.congr_fun (A.E.orMor_eq_orxViaAt hF hsec σ hz hy hzs hys) (o z hzs))
  have hker := p1o4_linKer_mpullPt (A.E.morIso σ) hF.2.isScSmooth (A.E.eqOn_morIso_of_functor hF σ) p'
    (p.restr_source_subset _ _) (mem_tgtSet hy) (A.E.morIso_ϕ_eq hz hy)
  have h2 := p1o4_tangentOr_mpullPt (A.E.morIso σ) hF.2 hF.2 (A.E.eqOn_morIso_of_functor hF σ) hsec hsec (mem_tgtSet hy) hys
    (A.E.morIso_ϕ_eq hz hy) p' (p.restr_source_subset _ _) hy0 hLy hz0 hLz hker (o z hzs)
  have h3 : (orxPt A.B z hzs).orTransfer p' hF.2 hzs (o z hzs) =
      p.orTransfer p' hF.2 hzs ((orxPt A.B z hzs).orTransfer p hF.2 hzs (o z hzs)) :=
    (DFunLike.congr_fun (ChartPoint.orTransfer_trans (orxPt A.B z hzs) p p' hF.2 hzs) (o z hzs)).symm
  refine (congrArg (fun a => (morPt σ hz hy p).tangentOr hF.2 hy0 hLy ((orxPt A.B y hys).orTransfer (morPt σ hz hy p) hF.2 hys a)) h1).trans
    (h2.trans ?_)
  have h4 : p'.tangentOr hF.2 hz0 hLz ((orxPt A.B z hzs).orTransfer p' hF.2 hzs (o z hzs)) =
      Module.Ray.map (maxPowEquiv (p.tangentKerEquiv p' hF.2 hz0))
        (p.tangentOr hF.2 hz0 hLz ((orxPt A.B z hzs).orTransfer p hF.2 hzs (o z hzs))) :=
    (congrArg (p'.tangentOr hF.2 hz0 hLz) h3).trans (p.tangentOr_orTransfer p' hF.2 hz0 hLz hzs _)
  have h5 : ∀ w, LinearEquiv.ofEq _ _ hker (p.tangentKerEquiv p' hF.2 hz0 w) = LinearEquiv.ofEq _ _ (linKer_morPt hF σ hz hy p hz0) w :=
    fun w => Subtype.ext (p1o4_coe_tangentKerEquiv_restr hF.2 hz0 p (isOpen_srcSet σ) (mem_srcSet hz) w)
  exact ray_map_maxPow_comp (p.tangentKerEquiv p' hF.2 hz0) (LinearEquiv.ofEq _ _ hker)
    (LinearEquiv.ofEq _ _ (linKer_morPt hF σ hz hy p hz0)) h5 h4

end Mor

/-! ## 3. The kernel as an oriented vector space -/

section Frame

variable {A : SEP.{u}} {f : A.Obj → A.W} {hF : A.E.IsScFredholmSectionFunctor f}
  {o : ∀ x (hx : x ∈ A.X.PObj.smoothSet), Orx f hF.2 x hx} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The kernel of `f'(y)` with the orientation given by `o` is the oriented space `(V, ρ)`**, through the map `ℓ` of the tangent
vectors at `y`: in a chart there is an isomorphism `e : V ≅ ker f'(y)` with `e(ℓ(α)) = α` for `α ∈ ker f'(y)`, which maps `ρ` to
the orientation of `ker f'(y)` given by `o`.  This does not depend on the chart (`HasKernelFrame.exists_equiv`). -/
def HasKernelFrame (hF : A.E.IsScFredholmSectionFunctor f) (o : ∀ x (hx : x ∈ A.X.PObj.smoothSet), Orx f hF.2 x hx) {y : A.Obj} (hys : y ∈ A.X.PObj.smoothSet)
    (ℓ : A.X.PObj.TangentSpace → V) (ρ : Module.Ray ℝ (maxPow V)) : Prop :=
  ∃ (p : ChartPoint A.B y) (hy0 : IsZeroAt A.P f y) (hL : A.B.IsLinSurjAt f y) (e : V ≃ₗ[ℝ] p.c.linKer f p.z),
    (∀ α, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y → chartVec p.c.isChart α ∈ p.c.linKer f p.z →
      (e (ℓ α) : p.c.φ.model.E 0) = chartVec p.c.isChart α) ∧
    p.tangentOr hF.2 hy0 hL ((orxPt A.B y hys).orTransfer p hF.2 hys (o y hys)) = Module.Ray.map (maxPowEquiv e) ρ

namespace HasKernelFrame

variable {y : A.Obj} {hys : y ∈ A.X.PObj.smoothSet} {ℓ : A.X.PObj.TangentSpace → V} {ρ : Module.Ray ℝ (maxPow V)}

lemma isZeroAt (h : HasKernelFrame hF o hys ℓ ρ) : IsZeroAt A.P f y := h.choose_spec.choose

lemma isLinSurjAt (h : HasKernelFrame hF o hys ℓ ρ) : A.B.IsLinSurjAt f y := h.choose_spec.choose_spec.choose

/-- The chart vectors in two charts. -/
lemma chartVec_eq_baseDeriv (hys : y ∈ A.X.PObj.smoothSet) (p q : ChartPoint A.B y) {α : A.X.PObj.TangentSpace}
    (hα : A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y) :
    chartVec q.c.isChart α = p.baseDeriv q (chartVec p.c.isChart α) := by
  have hzl : levelLift p.c.φ 1 y = p.z :=
    p.c.φ.model.E.toBase_injective 1 ((A.X.PObj.toBase_levelLift p.c.isChart p.mem_source
      (smoothSet_subset_levelSet 1 hys)).trans p.toBase_z.symm)
  have h := chartVec_eq_scDeriv_transition p.c.isChart q.c.isChart (p.baseRet_retract q) p.mem_source q.mem_source hα
  rw [hzl] at h
  exact h

/-- **The isomorphism `V ≅ ker f'(y)` in every chart.** -/
theorem exists_equiv (h : HasKernelFrame hF o hys ℓ ρ) (q : ChartPoint A.B y) (hy0 : IsZeroAt A.P f y) (hL : A.B.IsLinSurjAt f y) :
    ∃ e : V ≃ₗ[ℝ] q.c.linKer f q.z,
      (∀ α, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y → chartVec q.c.isChart α ∈ q.c.linKer f q.z →
        (e (ℓ α) : q.c.φ.model.E 0) = chartVec q.c.isChart α) ∧
      q.tangentOr hF.2 hy0 hL ((orxPt A.B y hys).orTransfer q hF.2 hys (o y hys)) = Module.Ray.map (maxPowEquiv e) ρ := by
  obtain ⟨p, _, _, e, h1, h2⟩ := h
  refine ⟨e.trans (p.tangentKerEquiv q hF.2 hy0), fun α hα hm => ?_, ?_⟩
  · have hm' : chartVec p.c.isChart α ∈ p.c.linKer f p.z := by
      have h3 := chartVec_eq_baseDeriv hys q p hα
      rw [h3, ← ChartPoint.coe_tangentKerEquiv q p hF.2 hy0 ⟨_, hm⟩]
      exact (q.tangentKerEquiv p hF.2 hy0 ⟨_, hm⟩).2
    refine (ChartPoint.coe_tangentKerEquiv p q hF.2 hy0 _).trans ?_
    exact (congrArg (p.baseDeriv q) (h1 α hα hm')).trans (chartVec_eq_baseDeriv hys p q hα).symm
  · have h3 : (orxPt A.B y hys).orTransfer q hF.2 hys (o y hys) =
        p.orTransfer q hF.2 hys ((orxPt A.B y hys).orTransfer p hF.2 hys (o y hys)) :=
      (DFunLike.congr_fun (ChartPoint.orTransfer_trans (orxPt A.B y hys) p q hF.2 hys) (o y hys)).symm
    refine (congrArg (q.tangentOr hF.2 hy0 hL) h3).trans ((p.tangentOr_orTransfer q hF.2 hy0 hL hys _).trans ?_)
    exact ray_map_maxPow_comp e (p.tangentKerEquiv q hF.2 hy0) _ (fun _ => rfl) h2

/-- **Transport along a morphism** `z → y`: the kernel at `z` read in a chart point `p`, and the map `ℓ` of the tangent vectors at `y` read in the
chart at `y` which `p` and the morphism give. -/
theorem of_mor (hsec : A.B.HasScPlusSectionsThrough) (ho : A.E.IsOrInvariant hF hsec o) (σ : A.Mor) {z : A.Obj} (hz : A.X.src σ = z)
    (hy : A.X.tgt σ = y) (hzs : z ∈ A.X.PObj.smoothSet) (hz0 : IsZeroAt A.P f z) (hLz : A.B.IsLinSurjAt f z) (p : ChartPoint A.B z)
    (e : V ≃ₗ[ℝ] p.c.linKer f p.z)
    (h1 : ∀ α, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y → chartVec (morPt σ hz hy p).c.isChart α ∈ p.c.linKer f p.z →
      (e (ℓ α) : p.c.φ.model.E 0) = chartVec (morPt σ hz hy p).c.isChart α)
    (h2 : p.tangentOr hF.2 hz0 hLz ((orxPt A.B z hzs).orTransfer p hF.2 hzs (o z hzs)) = Module.Ray.map (maxPowEquiv e) ρ) :
    HasKernelFrame hF o hys ℓ ρ := by
  have hk := linKer_morPt hF σ hz hy p hz0
  have hy0 := isZeroAt_of_mor hF σ hz hy hz0
  have hLy := isLinSurjAt_of_mor hF σ hz hy hzs hz0 hLz
  refine ⟨morPt σ hz hy p, hy0, hLy, e.trans (LinearEquiv.ofEq _ _ hk), fun α hα hm => h1 α hα (hk.symm ▸ hm), ?_⟩
  exact (tangentOr_morPt hF σ hz hy p hsec ho hzs hys hz0 hLz hy0 hLy).trans
    (ray_map_maxPow_comp e (LinearEquiv.ofEq _ _ hk) _ (fun _ => rfl) h2)

variable [FiniteDimensional ℝ V] {x : A.Obj}

/-- **The positive frames of the sheets of the solution set, for the trivial multisection**: the frame `v` of the tangent space is positive for the
orientation given by `o` if and only if `ℓ(v₁), …, ℓ(vₙ)` is a basis of `V` whose wedge spans `ρ`. -/
theorem isPos_iff (h : HasKernelFrame hF o hys ℓ ρ) (hsec : A.B.HasScPlusSectionsThrough) (K : KernelBranching A f (zeroMultisection A) x)
    {i : K.ι} (hy : y ∈ K.M i) {n : ℕ} (v : Fin n → A.X.PObj.TangentSpace) :
    (K.orTangent hF.2 hsec o i y).IsPos v ↔ (∀ j, v j ∈ A.X.PObj.submanifoldTangent (K.M i) y) ∧
      ∃ (hn : n = finrank ℝ V) (hw : LinearIndependent ℝ fun j => ℓ (v j)),
        rayOfNeZero ℝ (Polyfold.wedge (fun j => ℓ (v j)) hn) ((wedge_ne_zero_iff _).2 hw) = ρ := by
  have hy0 := h.isZeroAt
  have hL := h.isLinSurjAt
  obtain ⟨c', hc', hyc', hsub⟩ : ∃ c' : StrongBundleChart A.X.PObj A.P, A.B.IsChart c' ∧ y ∈ c'.φ.source ∧ c'.φ.source ⊆ K.O :=
    ⟨(orxPt A.B y hys).c.restrictInter K.isOpen_O, (orxPt A.B y hys).isChart.restrictInter K.isOpen_O,
      ⟨(orxPt A.B y hys).mem_source, K.mem_O hy⟩, fun _ h => h.2⟩
  obtain ⟨e, h1, h2⟩ := h.exists_equiv (chartPtOf c' hc' hyc' hys) hy0 hL
  have hdim : finrank ℝ (c'.linKer f (chartPtOf c' hc' hyc' hys).z) = K.dim i := p1o4_finrank_linKer hF.2 K hy hc' hyc' hsub
  constructor
  · rintro ⟨hd, hm⟩
    have hd' : K.dim i = n := hd
    subst hd'
    obtain ⟨hT, hmem, hne, hr⟩ := (p1k_mem_frames_iff hF.2 hsec o K hy hc' hyc' hsub hdim v).1 hm
    exact ⟨hT, (ray_wedge_iff e _ _ (fun j hj => h1 (v j) (hT j).1 hj) hmem hdim.symm h2).1 ⟨hne, hr⟩⟩
  · rintro ⟨hT, hn, hw, hr⟩
    have hd : K.dim i = n := (hdim.symm.trans e.finrank_eq.symm).trans hn.symm
    subst hd
    have hmem : ∀ j, chartVec c'.isChart (v j) ∈ c'.linKer f (chartPtOf c' hc' hyc' hys).z := fun j =>
      p1o4_chartVec_mem_linKer hF.2 K hy (chartPtOf c' hc' hyc' hys) (hT j)
    obtain ⟨hne, hr'⟩ := (ray_wedge_iff e _ _ (fun j hj => h1 (v j) (hT j).1 hj) hmem hdim.symm h2).2 ⟨hn, hw, hr⟩
    exact ⟨rfl, (p1k_mem_frames_iff hF.2 hsec o K hy hc' hyc' hsub hdim v).2 ⟨hT, hmem, hne, hr'⟩⟩

/-- **The tangent space of a sheet of the solution set is mapped bijectively to `V`.** -/
theorem bijOn (h : HasKernelFrame hF o hys ℓ ρ) (K : KernelBranching A f (zeroMultisection A) x) {i : K.ι} (hy : y ∈ K.M i) :
    BijOn ℓ (A.X.PObj.submanifoldTangent (K.M i) y) univ := by
  have hy0 := h.isZeroAt
  have hL := h.isLinSurjAt
  obtain ⟨c', hc', hyc', hsub⟩ : ∃ c' : StrongBundleChart A.X.PObj A.P, A.B.IsChart c' ∧ y ∈ c'.φ.source ∧ c'.φ.source ⊆ K.O :=
    ⟨(orxPt A.B y hys).c.restrictInter K.isOpen_O, (orxPt A.B y hys).isChart.restrictInter K.isOpen_O,
      ⟨(orxPt A.B y hys).mem_source, K.mem_O hy⟩, fun _ h => h.2⟩
  obtain ⟨e, h1, -⟩ := h.exists_equiv (chartPtOf c' hc' hyc' hys) hy0 hL
  have hmem : ∀ α ∈ A.X.PObj.submanifoldTangent (K.M i) y, chartVec c'.isChart α ∈ c'.linKer f (chartPtOf c' hc' hyc' hys).z :=
    fun α hα => p1o4_chartVec_mem_linKer hF.2 K hy (chartPtOf c' hc' hyc' hys) hα
  have himg : ∀ w ∈ c'.linKer f (chartPtOf c' hc' hyc' hys).z, ∃ α ∈ A.X.PObj.submanifoldTangent (K.M i) y, chartVec c'.isChart α = w := by
    have h3 := (K.tangent_eq i y hy c' hc' hsub hyc' _ (chartPtOf c' hc' hyc' hys).toBase_z).trans
      (kerSet_eq_coe_map_ker hF.2.isScSmooth (K.isScPlus i) (chartPtOf c' hc' hyc' hys) hsub (K.eq_of_mem hy))
    rw [p1k_subOp_eq hF.2 K hy (chartPtOf c' hc' hyc' hys) hsub, (chartPtOf c' hc' hyc' hys).map_ker_linZero hF.2 hy0] at h3
    exact fun w hw => h3.ge hw
  refine ⟨mapsTo_univ _ _, fun α hα β hβ hab => ?_, fun w _ => ?_⟩
  · refine chartVec_injOn c'.isChart hyc' hα.1 hβ.1 ?_
    exact (h1 α hα.1 (hmem α hα)).symm.trans ((congrArg (fun w => (e w).1) hab).trans (h1 β hβ.1 (hmem β hβ)))
  · obtain ⟨α, hα, hαw⟩ := himg _ (e w).2
    exact ⟨α, hα, e.injective (Subtype.ext ((h1 α hα.1 (hmem α hα)).trans hαw))⟩

end HasKernelFrame

/-- **General position for the trivial multisection over a base without boundary**: it suffices that `f'(y)` is onto at every zero. -/
theorem isInGeneralPosition_zeroMultisection (hF : A.E.IsScFredholmSectionFunctor f) (hd : ∀ x, A.X.PObj.degIndex x = 0)
    (hL : ∀ y, IsZeroAt A.P f y → A.B.IsLinSurjAt f y) : IsInGeneralPosition A f (zeroMultisection A) := by
  refine g3c_isInGeneralPosition_of_surjective hd fun x hpos L hLs => ?_
  have hy0 : IsZeroAt A.P f (A.X.PObj.levelVal 1 x) := by
    have h := (zeroMultisection_pos_iff _).1 hpos
    exact h.trans (congrArg (fiberZero A.P) (hF.1.1.1 (A.X.PObj.levelVal 1 x)))
  obtain ⟨c, hc, hyc⟩ : ∃ c : StrongBundleChart A.X.PObj A.P, A.B.IsChart c ∧ A.X.PObj.levelVal 1 x ∈ c.φ.source :=
    ⟨_, isChart_orChart _, mem_orChart _⟩
  rw [← (mem_support_linearization_zero_iff hF hc hyc hy0 L).1 hLs]
  refine (surjective_toIntr_subDeriv_iff hF.2.isScSmooth (isScPlusSectionOn_fiberZero isOpen_univ) hc (subset_univ _) hyc hy0).2 ?_
  have hz : c.φ.model.E.toBase 1 (levelLift c.φ 1 (A.X.PObj.levelVal 1 x)) = c.φ (A.X.PObj.levelVal 1 x) :=
    A.X.PObj.toBase_levelLift c.isChart hyc (levelVal_mem x)
  intro k hk
  rw [hz] at hk
  obtain ⟨v, hv⟩ := (hL _ hy0).linAt_surjective hF.2.isScSmooth hy0 hc hyc hz k hk
  have hzU : c.φ.model.E.toBase 1 (levelLift c.φ 1 (A.X.PObj.levelVal 1 x)) ∈ c.U :=
    mem_U_of_mem_O c.isRetraction (by rw [c.r_image, hz]; exact c.φ.mapsTo_model _ hyc)
  exact ⟨v, v.2, (linAt_principal_eq_subDeriv hF.2.isScSmooth hc hzU v).symm.trans hv⟩

end Frame

end GWMemoir.General
