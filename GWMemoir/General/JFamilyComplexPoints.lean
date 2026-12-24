import GWMemoir.General.JFamilyOrientationComplex
import GWMemoir.General.IndependenceCharts

/-!
# The complex orientation at a point and strong bundle equivalences

H. Hofer, K. Wysocki, E. Zehnder, *Polyfold and Fredholm Theory*, §12.5, Theorem 12.5.7; *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, Theorem 1.12 and Appendix 5.11.

Let `(ψ, Ψ) : W → W'` be a strong bundle equivalence with `Ψ ∘ f = f' ∘ ψ`, and let `x` be a smooth point.  Suppose that `f` at `x` and `f'` at
`ψ(x)` are complex linear up to sc⁺-operators for complex structures given at these two points only.  If the structures
correspond on the fibres, and on the tangent spaces up to an orientation preserving isomorphism of a finite-dimensional quotient, then the
orientation `Ψ^*o'` is the complex one at `x` if `o'` is the complex one at `ψ(x)`.

## Main results

* **`orTransfer_pullOr_of_isPointComplex`**: this comparison;
* `ComplexLine.isPointComplex`: the structures along a line at one time;
* **`ComplexLine.isComplexAt_of_field`**: the end of a line of complex structures, for an orientation which is the complex one for a
  field of complex structures.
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

universe u v

/-! ## 1. Comparison of the complex orientations at two points -/

section Compare

variable {M M' : SEP.{u}} {ϕ : EpFunctor M.X M'.X} {Φ : EpFunctor M.E.toEpGroupoid M'.E.toEpGroupoid}
  (h : M.E.IsStrongBundleEquivalence M'.E ϕ Φ)
  {f : M.Obj → M.W} {f' : M'.Obj → M'.W} (hF : M.E.IsScFredholmSectionFunctor f)
  (hF' : M'.E.IsScFredholmSectionFunctor f') (hpb : f = h.pullback f')
  (hsec : M.B.HasScPlusSectionsThrough) (hsec' : M'.B.HasScPlusSectionsThrough)
  {x : M.Obj} (hs : x ∈ M.X.PObj.smoothSet) (hs' : ϕ.obj x ∈ M'.X.PObj.smoothSet)

private lemma morPull_complexOr (p : ChartPoint M'.B (ϕ.obj x)) (hp : p.c.φ.source ⊆ h.locSet' x)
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

variable (q : ChartPoint M.B x) (hq : P1olFull q.c) (q' : ChartPoint M'.B (ϕ.obj x)) (hq' : P1olFull q'.c)
  {J : q.c.φ.model.E 0 →L[ℝ] q.c.φ.model.E 0} {I : q.c.F 0 →L[ℝ] q.c.F 0}
  {J' : q'.c.φ.model.E 0 →L[ℝ] q'.c.φ.model.E 0} {I' : q'.c.F 0 →L[ℝ] q'.c.F 0}

set_option maxHeartbeats 800000 in -- four chart points are compared
/-- **Comparison of the complex orientations at `x` and `ψ(x)`.**  In the charts the map `ψ` is linear, equal to `A`, and `Ψ` is equal to
`G` on the fibre over `x`; `G ∘ I = I' ∘ G`; and `A ∘ J = J' ∘ A` on the kernel of a map `ρ` onto a finite-dimensional space `U`, where `A`
induces an orientation preserving isomorphism `K : U → U'`.  If `o'` is the complex orientation at `ψ(x)`, then `Ψ^*o'` is the
complex orientation at `x`. -/
theorem orTransfer_pullOr_of_isPointComplex
    (pc : IsPointComplex f q (p1okRT q (p1ol_full_pT q hq) J) (p1okRK q (p1ol_full_pK q hq) I))
    (hJ'2 : ∀ v, J' (J' v) = -v) (hI'2 : ∀ v, I' (I' v) = -v)
    (hJ's : ∀ v ∈ q'.c.φ.model.E.smooth, J' v ∈ q'.c.φ.model.E.smooth)
    {A : q.c.φ.model.E 0 →L[ℝ] q'.c.φ.model.E 0} (hA1 : IsSc1 univ A) (hA2 : ∀ z v, scDeriv univ A z v = A v)
    (hA : ∀ y ∈ q.c.φ.source, q'.c.φ (ϕ.obj y) = A (q.c.φ y)) {G : q.c.F 0 →L[ℝ] q'.c.F 0}
    (hG : ∀ w : M.P ⁻¹' {x}, (q'.c.toPartialEquiv (Φ.obj w)).2 = G (q.c.toPartialEquiv w).2)
    (hI : ∀ k, G (I k) = I' (G k))
    {U U' : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [AddCommGroup U'] [Module ℝ U']
    [FiniteDimensional ℝ U'] {JU : Module.End ℝ U} {JU' : Module.End ℝ U'} {hU : JU * JU = -1}
    {hU' : JU' * JU' = -1} {ρ : q.c.φ.model.E 0 →ₗ[ℝ] U} {ρ' : q'.c.φ.model.E 0 →ₗ[ℝ] U'}
    (h1 : ∀ v, ρ (J v) = JU (ρ v)) (h1' : ∀ v, ρ' (J' v) = JU' (ρ' v))
    (h2 : Surjective ρ) (h2' : ∀ w, ∃ v ∈ q'.c.φ.model.E.smooth, ρ' v = w) {K : U ≃ₗ[ℝ] U'} (hK : PreservesRay hU hU' K)
    (hρ : ∀ v, ρ' (A v) = K (ρ v)) (hZ : ∀ v, ρ v = 0 → A (J v) = J' (A v))
    {o' : ∀ x (hs : x ∈ M'.X.PObj.smoothSet), Orx f' hF'.2 x hs} {hex'}
    (ho' : (orPt M'.B (ϕ.obj x) hs').orTransfer q' hF'.2 hs' (o' _ hs') =
      p1ohOr q' hF'.2 (p1okRT_sq _ (p1ol_full_pT q' hq') hJ'2) (p1okRK_sq _ (p1ol_full_pK q' hq') hI'2) hex')
    (hex) :
    (orPt M.B x hs).orTransfer q hF.2 hs (h.pullOr hF hF' hpb hsec hsec' o' x hs) = p1ohOr q hF.2 pc.T_sq pc.K_sq hex := by
  set a := imagePt h hs q' with ha
  set b := carriedPt h hs q' with hb
  have fa : P1olFull a.c := p1olFull_cutPt q' _ _ _ hq'
  have hlin : b.linSet f = a.linSet f' := h.linSet_loc hF hF' hpb hsec hsec' hs a (imagePt_sub h hs q')
  -- the structures in the chart point `a`
  let JTa : ↥a.T →L[ℝ] ↥a.T := p1okRT a (p1ol_full_pT a fa) J'
  let JKa : ↥a.K →L[ℝ] ↥a.K := p1okRK a (p1ol_full_pK a fa) I'
  have sT : ∀ v, JTa (JTa v) = -v := p1okRT_sq _ _ hJ'2
  have sK : ∀ v, JKa (JKa v) = -v := p1okRK_sq _ _ hI'2
  have cT : ∀ v, JTa (q'.transferT a v) = q'.transferT a (p1okRT q' (p1ol_full_pT q' hq') J' v) := fun v => Subtype.ext <| by
    rw [transferT_cutPt]
    exact congrArg J' (transferT_cutPt q' _ _ _ v)
  have cK : ∀ v, JKa (q'.transferK a v) = q'.transferK a (p1okRK q' (p1ol_full_pK q' hq') I' v) := fun v => Subtype.ext <| by
    rw [transferK_cutPt]
    exact congrArg I' (transferK_cutPt q' _ _ _ v)
  have eT : p1ohCj (q'.transferT a) (p1okRT q' (p1ol_full_pT q' hq') J') = JTa := ContinuousLinearMap.ext fun v => by
    obtain ⟨v, rfl⟩ := (q'.transferT a).surjective v
    rw [p1ohCj_apply, cT]
  have eK : p1ohCj (q'.transferK a) (p1okRK q' (p1ol_full_pK q' hq') I') = JKa := ContinuousLinearMap.ext fun v => by
    obtain ⟨v, rfl⟩ := (q'.transferK a).surjective v
    rw [p1ohCj_apply, cK]
  have hexa : ∃ T ∈ a.linSet f', ∀ v, T (JTa v) = JKa (T v) := by
    obtain ⟨T, hT, hTJ⟩ := id hex'
    have t := p1ok_transfer_mem q' a hF'.2 hs' hT hTJ
    rwa [eT, eK] at t
  have hexb : ∃ T ∈ b.linSet f, ∀ v, T (JTa v) = JKa (T v) := by
    obtain ⟨T, hT, hTJ⟩ := hexa
    exact ⟨T, by rw [hlin]; exact hT, hTJ⟩
  -- `o'` read in `a`
  have e2 : (orPt M'.B (ϕ.obj x) hs').orTransfer a hF'.2 hs' (o' _ hs') = p1ohOr a hF'.2 sT sK hexa := by
    rw [← ChartPoint.orTransfer_trans (orPt M'.B (ϕ.obj x) hs') q' a hF'.2 hs', Equiv.trans_apply]
    refine (congrArg (q'.orTransfer a hF'.2 hs') ho').trans ?_
    obtain ⟨T, hT, hTJ⟩ := id hex'
    exact (p1ok_or_transfer q' a hF'.2 hs' _ _ _
      (p1ok_transfer_mem q' a hF'.2 hs' hT hTJ)).trans (p1ol_or_congr a hF'.2 eT eK _ _ _ _ _ _)
  -- `Ψ^*o'` read in `b`
  have e1 : (orPt M.B x hs).orTransfer b hF.2 hs (h.pullOr hF hF' hpb hsec hsec' o' x hs) = p1ohOr b hF.2 sT sK hexb := by
    refine (orTransfer_mpullPt_orEqv h hF hF' hpb hsec hsec' hs a (imagePt_sub h hs q') hlin (o' _ hs')).trans ?_
    rw [e2]
    exact morPull_complexOr h hF hF' a (imagePt_sub h hs q') hlin sT sK hexa hexb
  -- the complex orientation at `x` read in `b`
  have bT : ∀ v, (q.transferT b v).1 = A v.1 := transferT_carriedPt h hs q' q hq hA1 hA2 hA
  have bK : ∀ v, (q.transferK b v).1 = G v.1 := transferK_carriedPt h hs q' q hG
  have pr : PreservesComplexOrientation q b (p1okRT q (p1ol_full_pT q hq) J) JTa (q.transferT b) :=
    PreservesComplexOrientation.of_read (ρ := ρ ∘ₗ q.T.subtype) (ρ' := ρ' ∘ₗ b.T.subtype) (hU := hU) (hU' := hU')
      pc.T_sq sT (transferT_mem_smoothT_iff hs q b) (fun v => h1 v.1) (fun v => h1' v.1)
      (fun w => let ⟨v, hv⟩ := h2 w; ⟨⟨v, p1ol_full_pT q hq v⟩, hv⟩)
      (fun w => let ⟨v, hvs, hv⟩ := h2' w; ⟨⟨v, p1ol_full_pT a fa v⟩, hvs, hv⟩) hK
      (fun v => (congrArg ρ' (bT v)).trans (hρ v.1))
      (fun v hv => Subtype.ext ((bT _).trans ((hZ v.1 hv).trans (congrArg _ (bT v).symm))))
  have e3 : q.orTransfer b hF.2 hs (p1ohOr q hF.2 pc.T_sq pc.K_sq hex) = p1ohOr b hF.2 sT sK hexb := by
    obtain ⟨hsm, Z, Z', hAZ, hZ, hZ', hj, hj', f1, f2, hlin', ⟨R, hR, hRs, hRZ⟩, hray⟩ := pr
    have hsb : ∀ v ∈ smoothT b, JTa v ∈ smoothT b := fun v hv => hJ's _ hv
    exact p1ohOr_conj_of_quotient q hF.2 pc.T_sq pc.K_sq hs b sT sK
      (fun k => Subtype.ext ((bK _).trans ((hI k.1).trans (congrArg _ (bK k).symm))))
      (q.transfer_mem_linSet b hF.2 hs) (fun T hT => q.conj_mem_linSet b hF.2 hs hT) hAZ hZ hZ' hlin' pc.smooth hsb hsm
      R hRs hRZ hray _ _
  refine (q.orTransfer b hF.2 hs).injective (Eq.trans ?_ e3.symm)
  exact (DFunLike.congr_fun (ChartPoint.orTransfer_trans (orPt M.B x hs) q b hF.2 hs) _).trans e1

end Compare

/-! ## 2. The ends of a line of complex structures -/

namespace ComplexLine

section Point

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {c : StrongBundleChart PX P}
  {F : (Fin 1 → unitInterval) × X → pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X)} {x : X}
  (D : ComplexLine c F x) {f : X → Y} (hc : B.IsChart c) (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
  [ParacompactSpace (pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X))]

include hf hsec in
/-- **The structures of the line at one time are complex structures at `x` for the section `F_t`.** -/
theorem isPointComplex {q : Fin 1 → unitInterval} (hq : prodSlice F q = f)
    (hJ : ∀ v ∈ c.φ.model.E.smooth, D.J (q 0) v ∈ c.φ.model.E.smooth) :
    IsPointComplex f (chartPtOf c hc D.source D.smooth) (p1okRT _ (p1ol_full_pT _ D.full) (D.J (q 0)))
      (p1okRK _ (p1ol_full_pK _ D.full) (D.I (q 0))) where
  T_sq := p1okRT_sq _ _ (D.J_sq _ (q 0).2)
  K_sq := p1okRK_sq _ _ (D.I_sq _ (q 0).2)
  smooth := fun v hv => hJ _ hv
  lin := by
    refine ⟨_, D.L_mem_linSet hc hf hsec hq, ?_⟩
    convert (chartPtOf c hc D.source D.smooth).isScPlusOp_zero D.smooth
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    have aux : ∀ v, D.L (q 0) v + D.I (q 0) (D.L (q 0) (D.J (q 0) v)) = 0 := fun v => by
      rw [D.L_J (q 0).2, D.I_sq _ (q 0).2, add_neg_cancel]
    exact aux v.1

omit [ParacompactSpace (pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X))] in
/-- **An orientation which is the complex one for a field of complex structures** is the complex one for the line if the structures at
`x` agree. -/
theorem isComplexAt_of_field {S : Set (c.φ.model.E 0)} (D' : ComplexField c f S) (hS : c.φ x ∈ S)
    {o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy} (h : D'.IsComplexAt hc D.source D.smooth hf hsec hS o)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hJ : D.J t = D'.J (p1okZ c D.source D.smooth))
    (hI : D.I t = D'.I (p1okZ c D.source D.smooth)) : D.IsComplexAt hc hf o ht := by
  have eT : D'.JT hc D.source D.smooth = p1okRT (chartPtOf c hc D.source D.smooth) (p1ol_full_pT _ D.full) (D.J t) := by
    rw [hJ]; rfl
  have eK : D'.JK hc D.source D.smooth = p1okRK (chartPtOf c hc D.source D.smooth) (p1ol_full_pK _ D.full) (D.I t) := by
    rw [hI]; rfl
  have hex := D'.ex hc D.source D.smooth hf hsec hS
  have hex' := hex
  rw [eT, eK] at hex'
  exact ⟨hex', Eq.trans h (p1ol_or_congr _ hf eT eK _ _ _ _ _ _)⟩

end Point

end ComplexLine

end GWMemoir.General
