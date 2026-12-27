import SFT.Orientation.BreakChange
import SFT.Building.NearIdentityPoints
import SFT.Building.TransitionFrame

/-!
# The derivative of the glued map at a point near a building with several floors

Sources: H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and Appendix 5.11; J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Lecture 9.2, Section 13.4 and Section 18.3.

Let `X` be a chart centred at a building with one floor and without nodes, and `Φ₀` an isomorphism from its centre to the member `Ψ'(p₀')` of a second chart `X'` for which all gluing parameters `r_l(p₀')` are positive. Off the discs the map of `Ψ'(p)` is `s_j(r) ∗ ũ_j`, `j` the floor of the point.

* `glDer`: the derivative of `s_j(r) ∗ ũ_j` at `p₀'` in the direction `w'`.
* **`Change.exists_velocity_glued`**: for a curve `p_t` in `X` through the centre there are the velocity `η` of the isomorphisms and one number `r` such that at all points off the discs, on all floors, `glDer(w') = DΘ (ξ + T(a,u) η) + r ∂_a`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.ChartData

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation Filler SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} (X : ChartData δ)

/-- The derivative of the shift of the floor `j` with respect to the gluing parameters. -/
def shDer (r : Fin X.B.top → ℝ) (j : Fin (X.B.top + 1)) : (Fin X.B.top → ℝ) →L[ℝ] ℝ := fderiv ℝ (fun r : Fin X.B.top → ℝ => gluedShift r j) r

/-- **The derivative of the glued map** `p ↦ s_j(r(p)) ∗ ũ_p(x)` at `p₀` in the direction `w`, at the points `x` off the discs on the floor `j`. -/
def glDer (p₀ : X.Sp 0) (x : (NodedSurface.sigma X.Y).S) (w : X.Sp 0) : ℝ × RN X.N :=
  derMap X.𝓕.𝔅 X.L p₀.1.2.2 x w.1.2.2 + (X.shDer p₀.1.1 (flo X.hB x) w.1.1, 0)

variable {X}

theorem floorIndex_eq_zero_of_ne {k : ℕ} {r : Fin k → ℝ} (hr : ∀ m, r m ≠ 0) (i : ℕ) : floorIndex r i = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun m _ h => hr m h.2)

theorem floorBottom_eq_zero_of_ne {k : ℕ} {r : Fin k → ℝ} (hr : ∀ m, r m ≠ 0) (i : Fin (k + 1)) : floorBottom r i = 0 :=
  le_antisymm (floorBottom_le_of_eq (r := r) (i := i) (j := 0) (by rw [floorIndex_eq_zero_of_ne hr, floorIndex_eq_zero_of_ne hr])) (Fin.zero_le _)

theorem differentiableAt_gluedShift {k : ℕ} {r : Fin k → ℝ} (hr : ∀ m, r m ≠ 0) (j : Fin (k + 1)) : DifferentiableAt ℝ (fun r : Fin k → ℝ => gluedShift r j) r := by
  have h1 := (contDiffAt_gluedShift_sub (r₀ := r) (i := 0) (j := j) (by rw [floorIndex_eq_zero_of_ne hr, floorIndex_eq_zero_of_ne hr])).differentiableAt (by simp)
  simpa only [gluedShift_zero, sub_zero] using h1

/-- **The variation of the glued surface** at `p₀` in the direction `w`: on every piece the derivative of the coordinates `(z, e)`, `z = R + i ϑ`, of the domain. -/
def glPar (p₀ : X.Sp 0) : X.Sp 0 →L[ℝ] NeckVars X.𝓕 p₀ :=
  ContinuousLinearMap.pi fun c => (fderiv ℝ (fun p : X.Sp 0 => famLog X.𝓕 p₀ p c) p₀ : X.Sp 0 →L[ℝ] (X.𝓕.T.F c).Npar (X.𝓕.parO p₀ c) × (X.𝓕.T.F c).𝔡.E)

theorem glPar_apply (p₀ w : X.Sp 0) (c : X.I) : X.glPar p₀ w c = fderiv ℝ (fun p : X.Sp 0 => famLog X.𝓕 p₀ p c) p₀ w := rfl

theorem differentiableAt_famLog {p₀ : X.Sp 0} (hp : p₀ ∈ X.O) (c : X.I) : DifferentiableAt ℝ (fun p : X.Sp 0 => famLog X.𝓕 p₀ p c) p₀ := by
  have e0 : (X.𝓕.parO p₀ c).1 = X.𝓕.famPar p₀ c := optO_val _ ((goodAt hp).param c)
  have h1 : DifferentiableAt ℝ (fun p => X.𝓕.famPar p c) p₀ := (X.𝓕.contDiffAt_famPar 0 (p := p₀) (mem_glueDom hp).1 c).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (parLog (X.𝓕.parO p₀ c)) (X.𝓕.famPar p₀ c) := by rw [← e0]; exact (contDiffAt_parLog _).differentiableAt (by simp)
  exact h2.comp p₀ h1

/-- **The formula for the variation of the glued surface**: at an interface pair `z` it is `(φ'(r) ṙ + ċ' - ċ)/T + i ϑ̇`, and the component in the parameters of the deformation is `v̇`. -/
theorem glPar_formula {p₀ : X.Sp 0} (hp : p₀ ∈ X.O) (hr : ∀ l, 0 < p₀.1.1 l) (c : X.I) (w : X.Sp 0) :
    (X.glPar p₀ w c).2 = w.2 c ∧ ∀ (z : IfacePair X.B) (e : (markedPieces X.B X.P c).X.nodes), Sym2.map (Sigma.mk c) e.1 = s(z.1.1, z.1.2) → (X.glPar p₀ w c).1.1 e =
      (((perOf X.B z.1.1)⁻¹ * (deriv Neck.expProfile (p₀.1.1 (ifaceIdx X.hB z)) * w.1.1 (ifaceIdx X.hB z) + ((ifPar X.hB z w.1.2.2).2.1 - (ifPar X.hB z w.1.2.2).1)) : ℝ) : ℂ) + ((ifPar X.hB z w.1.2.2).2.2.2 : ℂ) * Complex.I := by
  obtain ⟨D, h1, h2, h3⟩ := hasFDerivAt_famLog (𝓕 := X.𝓕) (p₀ := p₀) (mem_glueDom hp).1 (goodAt hp).param (fun z => hr _) c
  have h4 : X.glPar p₀ w c = D w := congrArg (fun T : X.Sp 0 →L[ℝ] (X.𝓕.T.F c).Npar (X.𝓕.parO p₀ c) × (X.𝓕.T.F c).𝔡.E => T w) h1.fderiv
  rw [h4]
  exact ⟨h2 w, fun z e he => h3 z e he w⟩

/-- The derivative of the value at `x` along a curve. -/
theorem hasDerivAt_uOf' {p₀ : X.Sp 0} {x : (NodedSurface.sigma X.Y).S} (hx : x ∉ X.B.punct) {p : ℝ → X.Sp 0} {w : X.Sp 0} (h0 : p 0 = p₀) (hp : HasDerivAt p w 0) :
    HasDerivAt (fun t => uOf (p t) x) (derMap X.𝓕.𝔅 X.L p₀.1.2.2 x w.1.2.2) 0 := by
  let _ := X.hB.fintypeFree
  subst h0
  let L₁ : X.Sp 0 →L[ℝ] (ZSp δ X.hB X.N) 0 := (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar)
  have k1 := hasFDerivAt_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) (p 0).1.2.2 hx
  have k2 : HasDerivAt (fun t => (p t).1.2.2) w.1.2.2 0 := L₁.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
  exact HasFDerivAt.comp_hasDerivAt (f := fun t => (p t).1.2.2) (0 : ℝ) k1 k2

/-- `glDer` is the derivative. -/
theorem hasFDerivAt_glued {p₀ : X.Sp 0} (hr : ∀ l, p₀.1.1 l ≠ 0) {x : (NodedSurface.sigma X.Y).S} (hx : x ∉ X.B.punct) {p : ℝ → X.Sp 0} {w : X.Sp 0} (h0 : p 0 = p₀) (hp : HasDerivAt p w 0) :
    HasDerivAt (fun t => tShift (gluedShift (p t).1.1 (flo X.hB x)) (uOf (p t) x)) (X.glDer p₀ x w) 0 := by
  let _ := X.hB.fintypeFree
  subst h0
  let L₂ : X.Sp 0 →L[ℝ] (Fin X.B.top → ℝ) := (ContinuousLinearMap.fst ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar)
  have h1 := hasDerivAt_uOf' hx rfl hp
  have k2 : HasDerivAt (fun t => (p t).1.1) w.1.1 0 := L₂.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
  have h2 : HasDerivAt (fun t => gluedShift (p t).1.1 (flo X.hB x)) (X.shDer (p 0).1.1 (flo X.hB x) w.1.1) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t => (p t).1.1) (0 : ℝ) (differentiableAt_gluedShift hr (flo X.hB x)).hasFDerivAt k2
  have h3 := h1.add (h2.prodMk (hasDerivAt_const (0 : ℝ) (0 : RN X.N)))
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact Prod.ext (by simp only [tShift, Pi.add_apply, Prod.fst_add]) (by simp only [tShift, Pi.add_apply, Prod.snd_add, add_zero])

end SFT.ChartData

namespace SFT.Orientation

open SmallDiskStructure FrozenBase LocalFamily

/-! ## 2. The lifts of the points off the discs -/

section Lift

variable {L : Type} {α : MarkedSurface L} {α' : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily α'} {o₀ : F.O} {o₀' : F'.O} {χ : (F.surf .exponential o₀).X.Iso (F'.surf .exponential o₀').X} {y : α'.marks → α.X.S}
  (g : PtGerm χ y) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {O : W → F.O} {q : W → α'.marks → α.X.S} {ν : W → F.Npar o₀ × F.𝔡.E} {ν' : W → F'.Npar o₀' × F'.𝔡.E}
  (h : NeckAlong o₀ O ν) (hq : ∀ i, ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E2) ∞ (fun w => q w i) 0) (hq0 : q 0 = y) (h' : NeckAlong o₀' (fun w => g.μ (movT O q w)) ν')

theorem surfZero_proj [IsEmpty α.X.nodes] {o : F.O} (h : o = 0) (p : α.X.S) : (surfZero h).φ (F.𝒟.proj (F.c .exponential o) p) = p := by
  subst h; exact (F.isoZero .exponential).1.φ.symm_apply_apply p

include h hq hq0 h' in
/-- **The maps `movedBack` give the inverse isomorphisms of the germ**: for `s` off the discs of `α'` the point `y = m_w⁻¹(s)` of `α` represents `φ_w⁻¹[s]`. -/
theorem eventually_inv_movedBack [IsEmpty α.X.nodes] [Finite α'.marks] (h0 : o₀ = 0) (hy : IsStartPt χ y) : ∀ᶠ w in 𝓝 (0 : W), ∀ s : α'.X.S, (∀ x, s ∉ F'.𝒟.cdisk x 1) →
    g.inv (movT O q w) (F'.𝒟.proj (F'.c .exponential (g.μ (movT O q w))) s) = F.𝒟.proj (F.c .exponential (O w)) ((surfZero h0).φ (movedBack g O q w (F'.𝒟.proj (F'.c .exponential o₀') s))) := by
  have hd : ∀ (p : α.X.S) x, p ∉ F.𝒟.cdisk x 1 := fun p x => isEmptyElim (nodeOf x)
  obtain ⟨k1, -, -⟩ := movedMap_spec g h hq hq0 h' hy fun i x => hd _ x
  obtain ⟨b1, -⟩ := movedBack_spec g h hq hq0 h' hy fun i x => hd _ x
  filter_upwards [k1, b1, h.exists_iso, h'.exists_iso, (tendsto_movT h hq hq0).eventually g.smooth] with w ⟨_, a1⟩ ⟨_, a2⟩ ⟨_, a3⟩ ⟨_, a4⟩ a5 s hs
  obtain ⟨p, -, hp⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c .exponential o₀)) (movedBack g O q w (F'.𝒟.proj (F'.c .exponential o₀') s))
  have e1 := a1 (movedBack g O q w (F'.𝒟.proj (F'.c .exponential o₀') s))
  rw [a2, a4 s hs] at e1
  have e2 : frM o₀ (O w) (movedBack g O q w (F'.𝒟.proj (F'.c .exponential o₀') s)) = F.𝒟.proj (F.c .exponential (O w)) p := (congrArg (frM o₀ (O w)) hp.symm).trans (a3 p (hd p))
  have e3 : (surfZero h0).φ (movedBack g O q w (F'.𝒟.proj (F'.c .exponential o₀') s)) = p := (congrArg (surfZero h0).φ hp.symm).trans (surfZero_proj h0 p)
  rw [e3, ← e2]
  exact (congrArg (g.inv (movT O q w)) e1).trans ((PtGerm.inv_apply g a5).1 _)

end Lift

end SFT.Orientation

namespace SFT.Perturbation.Change

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Filler SFT.Orientation LocalFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype fintypeFreeX

variable {X X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Change X X' hp' Φ₀)
  (hN : (NodedSurface.sigma X.Y).nodalPts = ∅)

/-! ## 3. The values of the glued maps -/

/-- The points of `X'` off the closed discs. -/
def OffDiscs (X' : ChartData δ) (x : (NodedSurface.sigma X'.Y).S) : Prop := x.2 ∉ (X'.𝓕.S.G x.1).𝒟.union

/-- The point `x` of `X'` in the glued surface `Ψ'(p₀')`. -/
def toGl (X' : ChartData δ) (p₀' : X'.Sp 0) (x : (NodedSurface.sigma X'.Y).S) : (NodedSurface.sigma (X'.glPieces p₀')).S :=
  ⟨x.1, (X'.𝓕.T.F x.1).𝒟.proj ((X'.𝓕.T.F x.1).c .exponential (X'.𝓕.parO p₀' x.1)) x.2⟩

theorem mem_dom_of_offDiscs {x : (NodedSurface.sigma X'.Y).S} (hx : OffDiscs X' x) (p : X'.Sp 0) : x.2 ∈ (X'.𝓕.S.G x.1).𝒟.dom (X'.𝓕.T.plumb (X'.𝓕.parO p) x.1) :=
  mem_dom_of_not_mem fun z hz => hx (mem_union.2 ⟨z, disk_subset_cdisk _ _ hz⟩)

/-- The glued map at the points off the discs. -/
theorem glueAt_offDiscs {x : (NodedSurface.sigma X'.Y).S} (hx : OffDiscs X' x) (hxp : x ∉ X'.B.punct) {p : X'.Sp 0} (hp : p ∈ X'.O) :
    x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p.1) ∧ glueAt X'.β X'.𝓕.𝔅 X'.L (X'.𝓕.agrees_parO p) p.1 x = tShift (gluedShift p.1.1 (flo X'.hB x)) (uOf p x) := by
  have d1 : x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p.1) := (mem_dom_iff_member (.of_mem (mem_glueDom hp)) (goodAt hp).param).2 (mem_dom_of_offDiscs hx p)
  refine ⟨d1, ?_⟩
  have h1 : glueAt X'.β X'.𝓕.𝔅 X'.L (X'.𝓕.agrees_parO p) p.1 x = repVal X'.𝓕.𝔅 X'.L X'.β p.1 x := vecGlue_proj (U := fun y => shiftedMap X'.𝓕.𝔅 X'.L p.1 ⟨x.1, y⟩) X'.hβ d1
  exact h1.trans (repVal_core X'.hβ (.of_mem (mem_glueDom hp)) (goodAt hp).param hx hxp)

include hN in
/-- The points `m_w⁻¹(x)` depend continuously on `w`. -/
theorem tendsto_bkB (y : X.Srf.S) : C.bkB 0 y = y ∧ Tendsto (fun w => C.bkB w y) (𝓝 0) (𝓝 y) := by
  obtain ⟨c, y₀⟩ := y
  have hem := isEmpty_nodesB hN c
  have hyd : ∀ i x, C.D.y c i ∉ (X.𝓕.T.F c).𝒟.cdisk x 1 := fun i x => isEmptyElim (nodeOf x)
  have : Finite (markedPieces X'.B X'.P (C.D.e c)).marks := (X'.𝓕.T.isUniformizing (C.D.e c)).adm.finite
  obtain ⟨-, k2, -⟩ := movedMap_spec (C.D.g c) (C.neckAlong_nuB hN c) (C.contMDiffAt_qB c) (C.qB_zero c) (C.neckAlong_nuB' hN c) (C.D.start c) hyd
  obtain ⟨b1, b2⟩ := movedBack_spec (C.D.g c) (C.neckAlong_nuB hN c) (C.contMDiffAt_qB c) (C.qB_zero c) (C.neckAlong_nuB' hN c) (C.D.start c) hyd
  have h1 := (b2 ((C.pcIso c).φ y₀) (by rw [C.nodalPts_glued hN c]; exact notMem_empty _)).continuousAt
  have h2 : ContinuousAt (fun w : C.Par => movedBack (C.D.g c) (C.oB c) (C.qB c) w ((C.pcIso c).φ y₀)) 0 := h1.comp (f := fun w : C.Par => (w, (C.pcIso c).φ y₀)) (Continuous.prodMk_left _).continuousAt
  have h3 : movedBack (C.D.g c) (C.oB c) (C.qB c) 0 ((C.pcIso c).φ y₀) = (surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).symm.φ y₀ :=
    (congrArg (movedBack (C.D.g c) (C.oB c) (C.qB c) 0) (k2 _)).symm.trans (b1.self_of_nhds.1 _)
  have h4 : ContinuousAt (fun w : C.Par => (surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).φ (movedBack (C.D.g c) (C.oB c) (C.qB c) w ((C.pcIso c).φ y₀))) 0 := (surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).φ.continuous.continuousAt.comp h2
  have h5 := h4.tendsto
  rw [h3] at h5
  have h6 : (surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).φ ((surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).symm.φ y₀) = y₀ := (surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).φ.apply_symm_apply y₀
  rw [h6] at h5
  exact ⟨congrArg (Sigma.mk (β := fun c => (X.Y c).S) c) ((congrArg (surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).φ h3).trans h6), ((isOpenEmbedding_pieceMk (Y := X.Y) c).continuous.tendsto y₀).comp h5⟩

theorem tendsto_subB : Tendsto (fun p => C.parAt p - C.b₀) (𝓝 X.center) (𝓝 0) := by
  simpa only [sub_self] using C.tendsto_parAt.sub_const C.b₀

/-- The gluing parameters of the images remain `≠ 0`. -/
theorem eventually_r_ne (hr : ∀ l, p₀'.1.1 l ≠ 0) : ∀ᶠ p in 𝓝 X.center, p ∈ X.O → ∀ l, (C.f p).1.1 l ≠ 0 := by
  have h1 : ∀ᶠ p' in 𝓝 p₀', ∀ l, p'.1.1 l ≠ 0 := eventually_all.2 fun l => by
    have h2 : Continuous fun p' : X'.Sp 0 => p'.1.1 l := (continuous_apply l).comp (continuous_fst.comp continuous_fst)
    exact h2.continuousAt.eventually_ne (hr l)
  exact eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually h1)

/-- The points which correspond to each other: punctures correspond to punctures. -/
theorem punct_of_glIso {x : (NodedSurface.sigma X'.Y).S} (hx : OffDiscs X' x) {y : X.Srf.S} (hy : C.glIso.φ y = toGl X' p₀' x) (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) : x ∈ X'.B.punct ↔ y ∈ X.B.punct := by
  obtain ⟨c', q⟩ := x
  obtain ⟨c, y₀⟩ := y
  have hem := isEmpty_nodesB hN c
  obtain rfl : C.D.e c = c' := congrArg Sigma.fst hy
  have h1 : (C.pcIso c).φ y₀ = _ := sigma_mk_injective (β := fun c' => (X'.glPieces p₀' c').S) hy
  have h2 : (surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).symm.φ y₀ = (X.𝓕.T.F c).𝒟.proj ((X.𝓕.T.F c).c .exponential (X.𝓕.parO X.center c)) y₀ :=
    (congrArg (surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).φ.symm (surfZero_proj (F := X.𝓕.T.F c) (parO_centerB X c) y₀)).symm.trans ((surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).φ.symm_apply_apply _)
  have h3 : C.S.ψ.φ (X.𝓕.T.pr (X.𝓕.parO X.center) c y₀) = X'.𝓕.T.pr (X'.𝓕.parO p₀') (C.D.e c) q :=
    (C.D.eq c _).trans (congrArg (Sigma.mk (β := fun c' => (X'.glPieces p₀' c').S) (C.D.e c)) ((congrArg (C.D.χ c).φ h2).symm.trans h1))
  exact C.S.punct c y₀ (mem_dom_of_not_mem fun z => isEmptyElim (nodeOf z)) _ q (mem_dom_of_offDiscs (x := ⟨C.D.e c, q⟩) hx p₀') h3

include hN in
/-- The value of the map of `Ψ(p)` at the moved point. -/
theorem eventually_oldVal (hT : X.B.top = 0) {c : X.I} {q : (X'.Y (C.D.e c)).S} (hx : OffDiscs X' ⟨C.D.e c, q⟩) {y₀ : (X.Y c).S} (hy : C.glIso.φ ⟨c, y₀⟩ = toGl X' p₀' ⟨C.D.e c, q⟩) (hyp : (⟨c, y₀⟩ : X.Srf.S) ∉ X.B.punct) :
    ∀ᶠ p in 𝓝 X.center, p ∈ X.O → C.M.oldVal p c q = uOf p (C.bkB (C.parAt p - C.b₀) ⟨c, y₀⟩) := by
  have hem := isEmpty_nodesB hN c
  have : Finite (markedPieces X'.B X'.P (C.D.e c)).marks := (X'.𝓕.T.isUniformizing (C.D.e c)).adm.finite
  have hG : IsOpen (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ := (X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl
  obtain ⟨K₀, k1, k2, k3⟩ := exists_compact_between (isCompact_singleton (x := (⟨c, y₀⟩ : X.Srf.S))) hG (by rintro _ rfl; rw [hN, union_empty]; exact hyp)
  have h1 := (C.tendsto_bkB hN ⟨c, y₀⟩).2.comp C.tendsto_subB
  have h2 := C.tendsto_subB.eventually (eventually_inv_movedBack (C.D.g c) (C.neckAlong_nuB hN c) (C.contMDiffAt_qB c) (C.qB_zero c) (C.neckAlong_nuB' hN c) (parO_centerB X c) (C.D.start c))
  have h1' : (C.pcIso c).φ y₀ = _ := sigma_mk_injective (β := fun c' => (X'.glPieces p₀' c').S) hy
  filter_upwards [h1.eventually (mem_interior_iff_mem_nhds.1 (k2 rfl)), h2, visible_center (X := X) ⟨k1, k3⟩, C.eventually_iso] with p a1 a2 a3 a4 hp
  obtain ⟨b1, b2, -⟩ := a4 hp
  have e1 := a2 q fun z hz => hx (mem_union.2 ⟨z, hz⟩)
  have e2 : ∀ b : C.Par, b = C.parAt p → ∀ y : (X.Y c).S, (C.D.g c).inv (tauB C.D X'.K b c) ((X'.𝓕.S.G (C.D.e c)).𝒟.proj ((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (tauB C.D X'.K b c))) q) = (X.𝓕.S.G c).𝒟.proj (GluingProfile.exponential.par (tauB C.D X'.K b c).1) y →
      C.M.oldVal p c q = repVal X.𝓕.𝔅 X.L X.β p.1 ⟨c, y⟩ := by
    rintro _ rfl y h
    exact C.M.oldVal_eq X.hβ b2 (mem_dom_of_not_mem fun z => isEmptyElim (nodeOf z)) h
  have e3 := e2 (C.b₀ + (C.parAt p - C.b₀)) (add_sub_cancel _ _) _ e1
  rw [← h1'] at e3
  refine e3.trans (((a3 hp _ a1).2).trans ?_)
  have e4 : ∀ j : Fin (X.B.top + 1), gluedShift p.1.1 j = 0 := fun j => by
    obtain rfl : j = 0 := Fin.ext (by have := j.2; change (j : ℕ) = 0; omega)
    exact gluedShift_zero
  rw [e4]
  exact Prod.ext (add_zero _) rfl

include hN in
/-- **The values of the maps along the transition.** Let `y` be the point of the centre which corresponds to `x`. Then for all `p` near the centre the glued map of `Ψ'(f(p))` at `x` is `(-d) ∗ Θ(ũ_p(y_p))`, with the moved points `y_p` and one number `d` for all points `x`. -/
theorem eventually_value (hr : ∀ l, p₀'.1.1 l ≠ 0) (hT : X.B.top = 0) {x : (NodedSurface.sigma X'.Y).S} (hx : OffDiscs X' x) (hxp : x ∉ X'.B.punct) {y : X.Srf.S} (hy : C.glIso.φ y = toGl X' p₀' x) :
    ∀ᶠ p in 𝓝 X.center, p ∈ X.O → tShift (gluedShift (C.f p).1.1 (flo X'.hB x)) (uOf (C.f p) x) =
        ((uOf p (C.bkB (C.parAt p - C.b₀) y)).1 - C.M.lev X'.lam p 0, C.Θ (uOf p (C.bkB (C.parAt p - C.b₀) y)).2) := by
  have hyp := fun h => hxp ((C.punct_of_glIso hx hy hN).2 h)
  obtain ⟨c', q⟩ := x
  obtain ⟨c, y₀⟩ := y
  obtain rfl : C.D.e c = c' := congrArg Sigma.fst hy
  filter_upwards [C.eventually_oldVal hN hT hx hy hyp, C.eventually_iso, C.eventually_r_ne hr] with p a1 a2 a3 hp
  obtain ⟨b1, b2, hq, -⟩ := a2 hp
  have hr' := r_nonneg hp
  obtain ⟨d1, d2⟩ := glueAt_offDiscs hx hxp hq
  have h1 := d2.symm.trans (C.tr.val_eq p b1 hr' c q d1 hxp)
  have h2 := C.T.newVal_shift (C.tr.sub b1) hr' c q
  have h3 : floorBottom (C.M.newR X'.lam p) (flo X'.hB ⟨C.D.e c, q⟩) = 0 := floorBottom_eq_zero_of_ne (fun l => by rw [← C.tr.r_eq p b1 hr']; exact a3 hp l) _
  rw [h3, a1 hp] at h2
  rw [h1]
  exact Prod.ext ((congrArg Prod.fst h2).trans (sub_eq_add_neg _ _).symm) (congrArg (fun z => C.Θ z.2) h2)

/-! ## 4. The derivative -/

include hN in
/-- **The parameters of the transition are differentiable** along a curve. -/
theorem exists_hasDerivAt_parAtB {q : ℝ → X.Sp 1} {q' : X.Sp 1} (h0 : X.Sp.toBase 1 (q 0) = X.center) (hq : HasDerivAt q q' 0) :
    ∃ b' : C.Par, HasDerivAt (fun t => C.parAt (X.Sp.toBase 1 (q t))) b' 0 ∧ ∀ c, (X.Sp.toBase 1 q').2 c = (b'.1 c).2 := by
  have h1 : DifferentiableAt ℝ (fun p : X.Sp 1 => C.M.x (X.Sp.toBase 1 p)) (q 0) :=
    ((C.M.contDiffOn 1).contDiffAt ((C.M.isOpen_U.preimage (X.Sp.toBase 1).continuous).mem_nhds (by change X.Sp.toBase 1 (q 0) ∈ C.M.U; rw [h0]; exact C.M.mem_U))).differentiableAt (by simp)
  have h2 : ∀ c, HasDerivAt (fun t => X.𝓕.famPar (X.Sp.toBase 1 (q t)) c) (0, (X.Sp.toBase 1 q').2 c) 0 := fun c => by
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun e => ?_) ?_
    · obtain ⟨y, -⟩ := exists_nodeOf e
      exact absurd (mem_nodalPts_sigma.2 y.2 : (⟨c, y.1⟩ : (NodedSurface.sigma X.Y).S) ∈ (NodedSurface.sigma X.Y).nodalPts) (by rw [hN]; exact notMem_empty _)
    · let L : X.Sp 0 →L[ℝ] (X.𝓕.S.G c).𝔡.E := (ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (X.𝓕.S.G c).𝔡.E) c).comp (ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar)
      exact (L.comp (X.Sp.toBase 1)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq
  exact ⟨_, (hasDerivAt_pi.2 h2).prodMk (h1.comp (0 : ℝ) hq.differentiableAt).hasDerivAt, fun c => rfl⟩

include hN in
/-- The derivative of the coordinates of the glued surface along the transition. -/
theorem fderiv_nuB'_eq {q : ℝ → X.Sp 1} {q' : X.Sp 1} (h0 : X.Sp.toBase 1 (q 0) = X.center) (hq : HasDerivAt q q' 0) (hm : ∀ᶠ t in 𝓝 (0 : ℝ), X.Sp.toBase 1 (q t) ∈ X.O) {w' : X'.Sp 0} (hf : HasDerivAt (fun t => C.f (X.Sp.toBase 1 (q t))) w' 0)
    {b' : C.Par} (hb : HasDerivAt (fun t => C.parAt (X.Sp.toBase 1 (q t))) b' 0) (c : X.I) : X'.glPar p₀' w' (C.D.e c) = fderiv ℝ (C.nuB' c) 0 b' := by
  have hpt : Tendsto (fun t => X.Sp.toBase 1 (q t)) (𝓝 0) (𝓝 X.center) := h0 ▸ ((X.Sp.toBase 1).continuous.continuousAt.comp hq.continuousAt).tendsto
  have e0 : C.parAt (X.Sp.toBase 1 (q 0)) - C.b₀ = 0 := by rw [h0, C.parAt_center, sub_self]
  have k1 : HasDerivAt (fun t => C.nuB' c (C.parAt (X.Sp.toBase 1 (q t)) - C.b₀)) (fderiv ℝ (C.nuB' c) 0 b') 0 :=
    (((C.neckAlong_nuB' hN c).smooth.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) (hb.sub_const C.b₀) e0.symm
  have k2 : HasDerivAt (fun t => famLog X'.𝓕 p₀' (C.f (X.Sp.toBase 1 (q t))) (C.D.e c)) (fderiv ℝ (fun p : X'.Sp 0 => famLog X'.𝓕 p₀' p (C.D.e c)) p₀' w') 0 :=
    (differentiableAt_famLog hp' (C.D.e c)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hf (by rw [h0, C.f_center])
  refine (k2.unique (k1.congr_of_eventuallyEq ?_))
  filter_upwards [hpt.eventually C.eventually_famPar, hm] with t a b
  have e1 := congrFun (a b) (C.D.e c)
  rw [C.newPar_apply] at e1
  have e2 : ∀ b : C.Par, b = C.parAt (X.Sp.toBase 1 (q t)) → parLog (X'.𝓕.parO p₀' (C.D.e c)) ((C.D.g c).μ (ptTau (X.𝓕.T.F c) (C.D.y c) (wB C.D X'.K b c))).1 = famLog X'.𝓕 p₀' (C.f (X.Sp.toBase 1 (q t))) (C.D.e c) := by
    rintro _ rfl; exact congrArg (parLog (X'.𝓕.parO p₀' (C.D.e c))) e1.symm
  exact (e2 _ (add_sub_cancel C.b₀ (C.parAt (X.Sp.toBase 1 (q t))))).symm

/-- The derivative of `t ↦ ũ_t(y_t)`. -/
def velVal (X : ChartData δ) (w : X.Sp 0) (η : X.Srf.S → E2) (y : X.Srf.S) : ℝ × RN X.N := derMap X.𝓕.𝔅 X.L X.v₀ y w.1.2.2 + X.Srf.d (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀) y (η y)

include hN in
/-- **The derivative of the transition at a point near a building with several floors.** -/
theorem exists_velocity_glued [Nonempty X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] (hr : ∀ l, p₀'.1.1 l ≠ 0) (hT : X.B.top = 0) {q : ℝ → X.Sp 1} {q' : X.Sp 1} (h0 : X.Sp.toBase 1 (q 0) = X.center) (hq : HasDerivAt q q' 0)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), X.Sp.toBase 1 (q t) ∈ X.O) {w' : X'.Sp 0} (hf : HasDerivAt (fun t => C.f (X.Sp.toBase 1 (q t))) w' 0) :
    ∃ (r : ℝ) (η : X.Srf.S → E2), SmoothVectorField η ∧ (∀ x ∈ X.B.special, η x = 0) ∧
      IsDbar X.Srf.j η ((Complex.I / 2) • (X.𝓕.domainVar.A (X.Sp.toBase 1 q').2 - C.glVar.A (X'.glPar p₀' w'))).val ∧
      ∀ x, OffDiscs X' x → x ∉ X'.B.punct → ∀ y, C.glIso.φ y = toGl X' p₀' x →
        X'.glDer p₀' x w' = ((velVal X (X.Sp.toBase 1 q') η y).1 + r, fderiv ℝ C.Θ (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 (velVal X (X.Sp.toBase 1 q') η y).2) := by
  let p : ℝ → X.Sp 0 := fun t => X.Sp.toBase 1 (q t)
  have hp : HasDerivAt p (X.Sp.toBase 1 q') 0 := (X.Sp.toBase 1).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq
  have hp0 : p 0 = X.center := h0
  have hpt : Tendsto p (𝓝 0) (𝓝 X.center) := hp0 ▸ hp.continuousAt.tendsto
  obtain ⟨b', hb, hv⟩ := C.exists_hasDerivAt_parAtB hN h0 hq
  let θ : ℝ → C.Par := fun t => C.parAt (p t) - C.b₀
  have hθ : HasDerivAt θ b' 0 := hb.sub_const C.b₀
  have hθ0 : θ 0 = 0 := by change C.parAt (p 0) - C.b₀ = 0; rw [hp0, C.parAt_center, sub_self]
  obtain ⟨η, k1, k2, k3, k4⟩ := C.exists_velocityB hN hθ hθ0 hv (C.fderiv_nuB'_eq hN h0 hq hm hf hb)
  refine ⟨-deriv (fun t => C.M.lev X'.lam (p t) 0) 0, η, k1, k2, k3, fun x hx hxp y hy => ?_⟩
  have hyp := fun h => hxp ((C.punct_of_glIso hx hy hN).2 h)
  have hG : HasDerivAt (fun t => uOf (p t) (C.bkB (θ t) y)) (velVal X (X.Sp.toBase 1 q') η y) 0 := by
    have h1 := hasDerivAt_move (F := fun z : ℝ × (NodedSurface.sigma X.Y).S => uOf (p z.1) z.2) (x := y) (mdifferentiableAt_uOf hq (by rw [hN, union_empty]; exact hyp)) (k4 y).1 (by rw [hθ0]; exact (C.tendsto_bkB hN y).1) (hasDerivAt_uOf hp0 hp hyp)
    have h2 : (fun y => uOf (p 0) y) = mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ := by rw [hp0]; rfl
    rw [h2, (k4 y).2] at h1
    exact h1
  have hL := hasFDerivAt_glued (X := X') hr hxp (p := fun t => C.f (p t)) (by change C.f (p 0) = _; rw [hp0, C.f_center]) hf
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), tShift (gluedShift (C.f (p t)).1.1 (flo X'.hB x)) (uOf (C.f (p t)) x) = ((uOf (p t) (C.bkB (θ t) y)).1 - C.M.lev X'.lam (p t) 0, C.Θ (uOf (p t) (C.bkB (θ t) y)).2) := by
    filter_upwards [hpt.eventually (C.eventually_value hN hr hT hx hxp hy), hm] with t a b using a b
  have g1 : HasDerivAt (fun t => (uOf (p t) (C.bkB (θ t) y)).1) (velVal X (X.Sp.toBase 1 q') η y).1 0 := (ContinuousLinearMap.fst ℝ ℝ (RN X.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hG
  have g2 : HasDerivAt (fun t => (uOf (p t) (C.bkB (θ t) y)).2) (velVal X (X.Sp.toBase 1 q') η y).2 0 := (ContinuousLinearMap.snd ℝ ℝ (RN X.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hG
  have l1 := (ContinuousLinearMap.fst ℝ ℝ (RN X'.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hL
  have l2 := (ContinuousLinearMap.snd ℝ ℝ (RN X'.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hL
  have m1 : HasDerivAt (fun t => C.M.lev X'.lam (p t) 0) ((velVal X (X.Sp.toBase 1 q') η y).1 - (X'.glDer p₀' x w').1) 0 := by
    refine (g1.sub l1).congr_of_eventuallyEq (hev.mono fun t ht => ?_)
    have := congrArg Prod.fst ht
    change _ = _ - (tShift (gluedShift (C.f (p t)).1.1 (flo X'.hB x)) (uOf (C.f (p t)) x)).1
    rw [ht]; ring
  have m2 : HasDerivAt (fun t => C.Θ (uOf (p t) (C.bkB (θ t) y)).2) (fderiv ℝ C.Θ (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 (velVal X (X.Sp.toBase 1 q') η y).2) 0 := by
    refine ((C.smooth_Θ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) g2 ?_
    rw [hθ0, (C.tendsto_bkB hN y).1, hp0]; rfl
  refine Prod.ext ?_ (l2.unique (m2.congr_of_eventuallyEq (hev.mono fun t ht => congrArg Prod.snd ht)))
  change (X'.glDer p₀' x w').1 = _ + -deriv _ 0
  rw [m1.deriv]; ring

end SFT.Perturbation.Change
