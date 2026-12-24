import GWMemoir.General.OrientationMorphismReading
import GWMemoir.General.OrientationField
import Polyfold.Chapter12.StabilizedKernelPull
import Polyfold.Chapter15.CanonicalOrientationEquivalence

/-!
# Complex orientations and strong bundle equivalences

H. Hofer, K. Wysocki, E. Zehnder, *Polyfold and Fredholm Theory*, §12.5, Theorem 12.5.7; *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, Theorem 1.12 and Appendix 5.11.

Let `(ψ, Ψ) : W → W'` be a strong bundle equivalence with `Ψ ∘ f = f' ∘ ψ`, and let `c`, `c'` be charts of `W` and `W'` in which
`(ψ, Ψ)` is linear.  If `c` and `c'` carry fields of complex structures (`ComplexField`) which correspond in the fibres, and in
the tangent spaces up to an orientation preserving isomorphism of a finite-dimensional quotient, then the complex orientation
of `DET(f', ψ(x))` corresponds to the one of `DET(f, x)`.

## Main results

* `carriedPt`: the chart point of `W` at `x` carried back from a chart point of `W'` at `ψ(x)`; `transferT_carriedPt`,
  `transferK_carriedPt`: the change of charts to it is the map `(ψ, Ψ)` read in the charts;
* **`eq_pullOr_of_isComplexAt`**: the comparison of the complex orientations;
* **`eq_pullOr_of_isComplexAt_of_linear`**: the case in which the structures of the tangent spaces correspond.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.EpStrongBundle Polyfold.SBLocalization

noncomputable section

namespace GWMemoir.General

open GWMemoir

universe u

section Restriction

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  {x : Obj} (q : ChartPoint B x) (hs : x ∈ X.PObj.smoothSet) {V : Set Obj} (hV : IsOpen V) (hxV : x ∈ V)

theorem p1olFull_cutPt (h : P1olFull q.c) : P1olFull (cutPt q hs hV hxV).c := fun z hz k => h z hz.1 k

theorem transferK_cutPt (k : ↥q.K) : (q.transferK (cutPt q hs hV hxV) k).1 = k.1 := by
  obtain ⟨v, rfl⟩ := (p1ohFK q).surjective k
  rw [p1ohFK_transfer]; rfl

end Restriction

section Equivalence

variable {M M' : SEP.{u}} {ϕ : EpFunctor M.X M'.X} {Φ : EpFunctor M.E.toEpGroupoid M'.E.toEpGroupoid}
  (h : M.E.IsStrongBundleEquivalence M'.E ϕ Φ)

/-! ## 1. The carried chart point -/

section Carried

variable {x : M.Obj} (hs : x ∈ M.X.PObj.smoothSet) (q' : ChartPoint M'.B (ϕ.obj x))

/-- The chart point `q'` at `ψ(x)`, restricted to the neighbourhood on which `(ψ, Ψ)` is invertible. -/
abbrev imagePt : ChartPoint M'.B (ϕ.obj x) := cutPt q' (h.smooth_obj hs) (h.isOpen_locSet' x) (h.obj_mem_locSet' x)

theorem imagePt_sub : (imagePt h hs q').c.φ.source ⊆ h.locSet' x := cutPt_sub _ _ _ _

/-- **The chart point at `x` carried back from `q'`.** -/
abbrev carriedPt : ChartPoint M.B x := (h.locIso x).mpullPt (imagePt h hs q') (imagePt_sub h hs q') (h.mem_locSet x) rfl

variable (q : ChartPoint M.B x)

/-- **The change of charts to the carried chart point is the derivative of `ψ` read in the charts**, for charts in which
`ψ` is the restriction of a linear map `A`. -/
theorem transferT_carriedPt (hq : P1olFull q.c) {A : q.c.φ.model.E 0 →L[ℝ] q'.c.φ.model.E 0} (hA1 : IsSc1 univ A)
    (hA2 : ∀ z v, scDeriv univ A z v = A v) (hA : ∀ y ∈ q.c.φ.source, q'.c.φ (ϕ.obj y) = A (q.c.φ y)) (v : ↥q.T) :
    (q.transferT (carriedPt h hs q') v).1 = A v.1 := by
  change q.baseDeriv (carriedPt h hs q') v.1 = A v.1
  rw [← hA2 q.z v.1]
  refine congrArg (fun L : q.c.φ.model.E 0 →L[ℝ] q'.c.φ.model.E 0 => L v.1) ?_
  refine scDeriv_eq_of_eqOn_relOpen (q.baseRet (carriedPt h hs q')).relOpen (q.isSc1_transition _) hA1 subset_rfl
    (subset_univ _) (fun u hu => ?_) (q.z_mem_baseRet _)
  obtain ⟨y, hy, hy', hyu⟩ := q.exists_eq_of_mem_baseRet _ hu
  change q.c.φ.transition (carriedPt h hs q').c.φ (r q.c.R u) = A u
  rw [hyu, q.c.φ.transition_apply _ hy]
  refine (hA y hy).trans (congrArg A (hyu.symm.trans (p1ol_full_r hq hu.1)))

/-- **On the fibres it is `Ψ` read in the charts.** -/
theorem transferK_carriedPt {G : q.c.F 0 →L[ℝ] q'.c.F 0}
    (hG : ∀ w : M.P ⁻¹' {x}, (q'.c.toPartialEquiv (Φ.obj w)).2 = G (q.c.toPartialEquiv w).2) (k : ↥q.K) :
    (q.transferK (carriedPt h hs q') k).1 = G k.1 := by
  obtain ⟨v, rfl⟩ := (p1ohFK q).surjective k
  rw [p1ohFK_transfer]
  exact hG v

end Carried

/-! ## 2. Comparison of the orientations -/

section Compare

variable {f : M.Obj → M.W} {f' : M'.Obj → M'.W} (hF : M.E.IsScFredholmSectionFunctor f)
  (hF' : M'.E.IsScFredholmSectionFunctor f') (hpb : f = h.pullback f')
  (hsec : M.B.HasScPlusSectionsThrough) (hsec' : M'.B.HasScPlusSectionsThrough)
  {x : M.Obj} (hs : x ∈ M.X.PObj.smoothSet) (hs' : ϕ.obj x ∈ M'.X.PObj.smoothSet)

/-- The complex orientation read in the carried chart point: the structures and the sets `Lin` are the same. -/
private lemma morPull_p1ohOr (p : ChartPoint M'.B (ϕ.obj x)) (hp : p.c.φ.source ⊆ h.locSet' x)
    (hlin : ((h.locIso x).mpullPt p hp (h.mem_locSet x) rfl).linSet f = p.linSet f') {JT : ↥p.T →L[ℝ] ↥p.T}
    {JK : ↥p.K →L[ℝ] ↥p.K} (h1 : ∀ v, JT (JT v) = -v) (h2 : ∀ v, JK (JK v) = -v)
    (hex : ∃ D ∈ p.linSet f', ∀ v, D (JT v) = JK (D v))
    (hex' : ∃ D ∈ ((h.locIso x).mpullPt p hp (h.mem_locSet x) rfl).linSet f, ∀ v, D (JT v) = JK (D v)) :
    (h.locIso x).morPull hF.2 hF'.2 p hp (h.mem_locSet x) rfl hlin (p1ohOr p hF'.2 h1 h2 hex) =
      p1ohOr ((h.locIso x).mpullPt p hp (h.mem_locSet x) rfl) hF.2 h1 h2 hex' := by
  obtain ⟨D', hD', hDJ'⟩ := id hex'
  have hD : D' ∈ p.linSet f' := by rw [← hlin]; exact hD'
  refine (p1ohOr_eq_iff _ hF.2 h1 h2 hex' hD' hDJ' _).2 ?_
  exact ((h.locIso x).morPull_apply hF.2 hF'.2 p hp (h.mem_locSet x) rfl hlin _ hD' hD).trans
    (p1ohOr_apply p hF'.2 h1 h2 hex hD hDJ')

variable {c : StrongBundleChart M.X.PObj M.P} (hc : M.B.IsChart c) {c' : StrongBundleChart M'.X.PObj M'.P} (hc' : M'.B.IsChart c')
  (hx : x ∈ c.φ.source) (hx' : ϕ.obj x ∈ c'.φ.source) {S : Set (c.φ.model.E 0)} {S' : Set (c'.φ.model.E 0)}
  (D : ComplexField c f S) (D' : ComplexField c' f' S') (hS : c.φ x ∈ S) (hS' : c'.φ (ϕ.obj x) ∈ S')
  {o : ∀ x (hs : x ∈ M.X.PObj.smoothSet), Orx f hF.2 x hs} {o' : ∀ x (hs : x ∈ M'.X.PObj.smoothSet), Orx f' hF'.2 x hs}

/-- **Comparison of the complex orientations at `x` and `ψ(x)`.**  In the charts `c` and `c'` the map `ψ` is linear, equal to
`A`, and `Ψ` is equal to `G` on the fibre over `x`.  The complex structures `I`, `I'` of the fibres correspond under `G`.  The
complex structures `J`, `J'` of the tangent spaces correspond under `A` on the kernel of a map `ρ` onto a finite-dimensional
space `U`, and `A` induces an orientation preserving isomorphism `K : U → U'`.  If `o` and `o'` are the complex orientations
at `x` and `ψ(x)`, then `o = Ψ^*o'` at `x`. -/
theorem eq_pullOr_of_isComplexAt
    (hJ : ∀ v ∈ c.φ.model.E.smooth, D.J (p1okZ c hx hs) v ∈ c.φ.model.E.smooth)
    (hJ' : ∀ v ∈ c'.φ.model.E.smooth, D'.J (p1okZ c' hx' hs') v ∈ c'.φ.model.E.smooth)
    {A : c.φ.model.E 0 ≃L[ℝ] c'.φ.model.E 0} (hA1 : IsSc1 univ A) (hA2 : ∀ z v, scDeriv univ A z v = A v)
    (hA : ∀ y ∈ c.φ.source, c'.φ (ϕ.obj y) = A (c.φ y)) {G : c.F 0 ≃L[ℝ] c'.F 0}
    (hG : ∀ w : M.P ⁻¹' {x}, (c'.toPartialEquiv (Φ.obj w)).2 = G (c.toPartialEquiv w).2)
    (hI : ∀ k, G (D.I (p1okZ c hx hs) k) = D'.I (p1okZ c' hx' hs') (G k))
    {U U' : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [AddCommGroup U'] [Module ℝ U']
    [FiniteDimensional ℝ U'] {JU : Module.End ℝ U} {JU' : Module.End ℝ U'} {hU : JU * JU = -1}
    {hU' : JU' * JU' = -1} {ρ : c.φ.model.E 0 →ₗ[ℝ] U} {ρ' : c'.φ.model.E 0 →ₗ[ℝ] U'}
    (h1 : ∀ v, ρ (D.J (p1okZ c hx hs) v) = JU (ρ v)) (h1' : ∀ v, ρ' (D'.J (p1okZ c' hx' hs') v) = JU' (ρ' v))
    (h2 : Surjective ρ) (h2' : ∀ w, ∃ v ∈ c'.φ.model.E.smooth, ρ' v = w) {K : U ≃ₗ[ℝ] U'} (hK : PreservesRay hU hU' K)
    (hρ : ∀ v, ρ' (A v) = K (ρ v))
    (hZ : ∀ v, ρ v = 0 → A (D.J (p1okZ c hx hs) v) = D'.J (p1okZ c' hx' hs') (A v))
    (ho : D.IsComplexAt hc hx hs hF.2 hsec hS o) (ho' : D'.IsComplexAt hc' hx' hs' hF'.2 hsec' hS' o') :
    o x hs = h.pullOr hF hF' hpb hsec hsec' o' x hs := by
  set q := chartPtOf c hc hx hs with hq
  set q' := chartPtOf c' hc' hx' hs' with hq'
  set a := imagePt h hs q' with ha
  set b := carriedPt h hs q' with hb
  have fa : P1olFull a.c := p1olFull_cutPt q' _ _ _ D'.full
  have hlin : b.linSet f = a.linSet f' := h.linSet_loc hF hF' hpb hsec hsec' hs a (imagePt_sub h hs q')
  -- the structures in the chart point `a`
  let JTa : ↥a.T →L[ℝ] ↥a.T := p1okRT a (p1ol_full_pT a fa) (D'.J (p1okZ c' hx' hs'))
  let JKa : ↥a.K →L[ℝ] ↥a.K := p1okRK a (p1ol_full_pK a fa) (D'.I (p1okZ c' hx' hs'))
  have sT : ∀ v, JTa (JTa v) = -v := p1okRT_sq _ _ (D'.J_sq _ (ComplexField.z_mem hx' hs' hS'))
  have sK : ∀ v, JKa (JKa v) = -v := p1okRK_sq _ _ (D'.I_sq _ (ComplexField.z_mem hx' hs' hS'))
  have cT : ∀ v, JTa (q'.transferT a v) = q'.transferT a (D'.JT hc' hx' hs' v) := fun v => Subtype.ext <| by
    rw [transferT_cutPt]
    exact congrArg (D'.J (p1okZ c' hx' hs')) (transferT_cutPt q' _ _ _ v)
  have cK : ∀ v, JKa (q'.transferK a v) = q'.transferK a (D'.JK hc' hx' hs' v) := fun v => Subtype.ext <| by
    rw [transferK_cutPt]
    exact congrArg (D'.I (p1okZ c' hx' hs')) (transferK_cutPt q' _ _ _ v)
  have eT : p1ohCj (q'.transferT a) (D'.JT hc' hx' hs') = JTa := ContinuousLinearMap.ext fun v => by
    obtain ⟨v, rfl⟩ := (q'.transferT a).surjective v
    rw [p1ohCj_apply, cT]
  have eK : p1ohCj (q'.transferK a) (D'.JK hc' hx' hs') = JKa := ContinuousLinearMap.ext fun v => by
    obtain ⟨v, rfl⟩ := (q'.transferK a).surjective v
    rw [p1ohCj_apply, cK]
  have hexa : ∃ T ∈ a.linSet f', ∀ v, T (JTa v) = JKa (T v) := by
    obtain ⟨T, hT, hTJ⟩ := D'.ex hc' hx' hs' hF'.2 hsec' hS'
    have t := p1ok_transfer_mem q' a hF'.2 hs' hT hTJ
    rwa [eT, eK] at t
  have hexb : ∃ T ∈ b.linSet f, ∀ v, T (JTa v) = JKa (T v) := by
    obtain ⟨T, hT, hTJ⟩ := hexa
    exact ⟨T, by rw [hlin]; exact hT, hTJ⟩
  -- `o'` read in `a`
  have e2 : (orPt M'.B (ϕ.obj x) hs').orTransfer a hF'.2 hs' (o' _ hs') = p1ohOr a hF'.2 sT sK hexa := by
    rw [← ChartPoint.orTransfer_trans (orPt M'.B (ϕ.obj x) hs') q' a hF'.2 hs', Equiv.trans_apply]
    refine (congrArg (q'.orTransfer a hF'.2 hs') ho').trans ?_
    obtain ⟨T, hT, hTJ⟩ := id (D'.ex hc' hx' hs' hF'.2 hsec' hS')
    exact (p1ok_or_transfer q' a hF'.2 hs' (D'.JT_sq hc' hx' hs' hS') (D'.JK_sq hc' hx' hs' hS') _
      (p1ok_transfer_mem q' a hF'.2 hs' hT hTJ)).trans (p1ol_or_congr a hF'.2 eT eK _ _ _ _ _ _)
  -- `Ψ^*o'` read in `b`
  have e1 : (orPt M.B x hs).orTransfer b hF.2 hs (h.pullOr hF hF' hpb hsec hsec' o' x hs) = p1ohOr b hF.2 sT sK hexb := by
    refine (orTransfer_mpullPt_orEqv h hF hF' hpb hsec hsec' hs a (imagePt_sub h hs q') hlin (o' _ hs')).trans ?_
    rw [e2]
    exact morPull_p1ohOr h hF hF' a (imagePt_sub h hs q') hlin sT sK hexa hexb
  -- `o` read in `b`
  have bT : ∀ v, (q.transferT b v).1 = A v.1 :=
    transferT_carriedPt h hs q' q D.full (A := (A : c.φ.model.E 0 →L[ℝ] c'.φ.model.E 0)) hA1 hA2 hA
  have bK : ∀ v, (q.transferK b v).1 = G v.1 :=
    transferK_carriedPt h hs q' q (G := (G : c.F 0 →L[ℝ] c'.F 0)) hG
  have pc := D.isPointComplex hc hx hs hF.2 hsec hS hJ
  have hsb : ∀ v ∈ smoothT b, JTa v ∈ smoothT b := fun v hv => hJ' _ hv
  have pr : PreservesComplexOrientation q b (D.JT hc hx hs) JTa (q.transferT b) :=
    PreservesComplexOrientation.of_read (ρ := ρ ∘ₗ q.T.subtype) (ρ' := ρ' ∘ₗ b.T.subtype) (hU := hU) (hU' := hU')
      pc.T_sq sT (transferT_mem_smoothT_iff hs q b) (fun v => h1 v.1) (fun v => h1' v.1)
      (fun w => let ⟨v, hv⟩ := h2 w; ⟨⟨v, p1ol_full_pT q D.full v⟩, hv⟩)
      (fun w => let ⟨v, hvs, hv⟩ := h2' w; ⟨⟨v, p1ol_full_pT a fa v⟩, hvs, hv⟩) hK
      (fun v => (congrArg ρ' (bT v)).trans (hρ v.1))
      (fun v hv => Subtype.ext ((bT _).trans ((hZ v.1 hv).trans (congrArg _ (bT v).symm))))
  have e3 : q.orTransfer b hF.2 hs (p1ohOr q hF.2 pc.T_sq pc.K_sq (D.ex hc hx hs hF.2 hsec hS)) =
      p1ohOr b hF.2 sT sK hexb := by
    obtain ⟨hsm, Z, Z', hAZ, hZ, hZ', hj, hj', f1, f2, hlin', ⟨R, hR, hRs, hRZ⟩, hray⟩ := pr
    exact p1ohOr_conj_of_quotient q hF.2 pc.T_sq pc.K_sq hs b sT sK
      (fun k => Subtype.ext ((bK _).trans ((hI k.1).trans (congrArg _ (bK k).symm))))
      (q.transfer_mem_linSet b hF.2 hs) (fun T hT => q.conj_mem_linSet b hF.2 hs hT) hAZ hZ hZ' hlin' pc.smooth hsb hsm
      R hRs hRZ hray _ _
  have e4 : (orPt M.B x hs).orTransfer b hF.2 hs (o x hs) = p1ohOr b hF.2 sT sK hexb := by
    rw [← ChartPoint.orTransfer_trans (orPt M.B x hs) q b hF.2 hs, Equiv.trans_apply]
    exact (congrArg (q.orTransfer b hF.2 hs) ho).trans e3
  exact ((orPt M.B x hs).orTransfer b hF.2 hs).injective (e4.trans e1.symm)

/-- **Comparison of the complex orientations at `x` and `ψ(x)`** if the complex structures of the tangent spaces and of the
fibres correspond. -/
theorem eq_pullOr_of_isComplexAt_of_linear
    (hJ : ∀ v ∈ c.φ.model.E.smooth, D.J (p1okZ c hx hs) v ∈ c.φ.model.E.smooth)
    (hJ' : ∀ v ∈ c'.φ.model.E.smooth, D'.J (p1okZ c' hx' hs') v ∈ c'.φ.model.E.smooth)
    {A : c.φ.model.E 0 ≃L[ℝ] c'.φ.model.E 0} (hA1 : IsSc1 univ A) (hA2 : ∀ z v, scDeriv univ A z v = A v)
    (hA : ∀ y ∈ c.φ.source, c'.φ (ϕ.obj y) = A (c.φ y)) {G : c.F 0 ≃L[ℝ] c'.F 0}
    (hG : ∀ w : M.P ⁻¹' {x}, (c'.toPartialEquiv (Φ.obj w)).2 = G (c.toPartialEquiv w).2)
    (hI : ∀ k, G (D.I (p1okZ c hx hs) k) = D'.I (p1okZ c' hx' hs') (G k))
    (hAJ : ∀ v, A (D.J (p1okZ c hx hs) v) = D'.J (p1okZ c' hx' hs') (A v))
    (ho : D.IsComplexAt hc hx hs hF.2 hsec hS o) (ho' : D'.IsComplexAt hc' hx' hs' hF'.2 hsec' hS' o') :
    o x hs = h.pullOr hF hF' hpb hsec hsec' o' x hs :=
  eq_pullOr_of_isComplexAt h hF hF' hpb hsec hsec' hs hs' hc hc' hx hx' D D' hS hS' hJ hJ' hA1 hA2 hA hG hI
    (U := PUnit) (U' := PUnit) (JU := 0) (JU' := 0) (hU := Subsingleton.elim _ _) (hU' := Subsingleton.elim _ _)
    (ρ := 0) (ρ' := 0) (K := LinearEquiv.refl ℝ PUnit) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨0, rfl⟩)
    (fun _ => ⟨0, zero_mem _, rfl⟩) (PreservesRay.of_linear _ _ _ fun _ => rfl) (fun _ => rfl) (fun v _ => hAJ v) ho ho'

end Compare

end Equivalence

end GWMemoir.General
