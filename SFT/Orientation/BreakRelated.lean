import SFT.Orientation.BreakValues
import SFT.Orientation.BreakCorrect
import SFT.Orientation.GlueLevels
import SFT.Orientation.CentreRelated
import SFT.Perturbation.VisibleRigidSame

/-!
# The derivative of a transition at a point near a building with several floors

Sources: J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Lecture 9.2 and Section 18.3; H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1.

Let `y` be a building with one floor and without nodes, and let `Φ₀` be an isomorphism from `y` to the member `Ψ'(p₀')` of a chart `X'` for which all gluing parameters `r_l(p₀')` are positive. Let `t = Df(q)` be the derivative of the transition in the direction `q`.

* `dtrG`: the derivative of the transition at `y`.
* `exists_glCurve`: the curves in smooth directions.
* **`exists_velocity_all`**: for every direction `q` there are a vector field `η` and a number `r` with `glDer(t) = DΘ (w₂ + T(a,u) η) + r ∂_a` off the discs, `w₂` the variables of `q` in the chart centred at `y`.
* `anchors_glued`, `con_glued`: the derivatives of the conditions of `X'`.
* `lev_glued`: the derivatives of the conditions on the `ℝ`-component.
* **`exists_related_glued_on`**, `exists_related_glued_zero`: the relation with the shift also on a part of the trivial cylinders, or on all of them.
* **`exists_related_glued`**: so there is an element `w₁` of the glued family, with the variation `dR + i dϑ` of the glued surface in the direction `t`, which is related to `w₂`, satisfies the constraints and has the difference of levels `ds_u(ṙ) - ds_v(ṙ)`, where `s_j(r)` is the shift of the floor `j`.
* **`hasLevelDiff_glued`**: the condition `HasLevelDiff`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The conditions of a chart along a curve -/

namespace ChartData

variable {X' : ChartData δ}

/-- `glDer` as a linear map. -/
def glDerL (p₀ : X'.Sp 0) (x : (NodedSurface.sigma X'.Y).S) : X'.Sp 0 →L[ℝ] ℝ × RN X'.N :=
  derMap X'.𝓕.𝔅 X'.L p₀.1.2.2 x ∘L (ContinuousLinearMap.snd ℝ (FloorNode X'.B → ℂ) ((ZSp δ X'.hB X'.N) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin X'.B.top → ℝ) ((FloorNode X'.B → ℂ) × (ZSp δ X'.hB X'.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ X'.𝓕.DefPar) +
    ContinuousLinearMap.inl ℝ ℝ (RN X'.N) ∘L X'.shDer p₀.1.1 (flo X'.hB x) ∘L (ContinuousLinearMap.fst ℝ (Fin X'.B.top → ℝ) ((FloorNode X'.B → ℂ) × (ZSp δ X'.hB X'.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ X'.𝓕.DefPar)

theorem glDerL_apply (p₀ : X'.Sp 0) (x : (NodedSurface.sigma X'.Y).S) (w : X'.Sp 0) : glDerL p₀ x w = X'.glDer p₀ x w := rfl

/-- **The averages over the anchors do not change** along a curve in `O`. -/
theorem sum_anchors_eq_zero {p₀ : X'.Sp 0} {p : ℝ → X'.Sp 0} {w : X'.Sp 0} (h0 : p 0 = p₀) (hp : HasDerivAt p w 0) (hm : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ X'.O) (j : Fin (X'.B.top + 1)) :
    ∑ x ∈ X'.A.Υ j, (derMap X'.𝓕.𝔅 X'.L p₀.1.2.2 x w.1.2.2).1 = 0 := by
  have h1 : HasDerivAt (fun t => ∑ x ∈ X'.A.Υ j, (uOf (p t) x).1) (∑ x ∈ X'.A.Υ j, (derMap X'.𝓕.𝔅 X'.L p₀.1.2.2 x w.1.2.2).1) 0 :=
    HasDerivAt.fun_sum fun x hx => (ContinuousLinearMap.fst ℝ ℝ (RN X'.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_uOf' (X'.A.off j x hx) h0 hp)
  have hc : ((X'.A.Υ j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X'.A.nonempty j))
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (((X'.A.Υ j).card : ℝ) * X'.lam j)).congr_of_eventuallyEq ?_)
  filter_upwards [hm] with t ht
  have h2 : ((X'.A.Υ j).card : ℝ)⁻¹ * ∑ x ∈ X'.A.Υ j, (uOf (p t) x).1 = X'.lam j := congrFun (level_eq ht) j
  rw [← h2, mul_inv_cancel_left₀ hc]

/-- **The condition on the `ℝ`-component** at a point of the second kind, along a curve in `O`. -/
theorem lev_eq_zero {p₀ : X'.Sp 0} {p : ℝ → X'.Sp 0} {w : X'.Sp 0} (h0 : p 0 = p₀) (hp : HasDerivAt p w 0) (hm : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ X'.O) {z : (NodedSurface.sigma X'.Y).S} (hz : z ∈ X'.K.pts) (hl : (X'.K.type z).lev.isSome) :
    (derMap X'.𝓕.𝔅 X'.L p₀.1.2.2 z w.1.2.2).1 = 0 := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hl
  have h1 : HasDerivAt (fun t => (uOf (p t) z).1) (derMap X'.𝓕.𝔅 X'.L p₀.1.2.2 z w.1.2.2).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (RN X'.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_uOf' (X'.K.notMem_punct hz (X'.K.self_mem hz)) h0 hp)
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (X'.lam (flo X'.hB z) + r)).congr_of_eventuallyEq (hm.mono fun t ht => ?_))
  have h2 := ((ChartData.sat ht) z hz).2.2
  have h3 : anchorLevel X'.𝓕.𝔅 X'.L X'.hB X'.A (p t).1.2.2 (flo X'.hB z) = X'.lam (flo X'.hB z) := congrFun (level_eq ht) _
  rw [ConstraintType.dev, hr, h3] at h2
  change (uOf (p t) z).1 - X'.lam (flo X'.hB z) - r = 0 at h2
  change (uOf (p t) z).1 = X'.lam (flo X'.hB z) + r
  linarith

/-- **The conditions at the points `Ξ`** along a curve in `O`. -/
theorem con_eq_zero {p₀ : X'.Sp 0} {p : ℝ → X'.Sp 0} {w : X'.Sp 0} (h0 : p 0 = p₀) (hp : HasDerivAt p w 0) (hm : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ X'.O) {z : (NodedSurface.sigma X'.Y).S} (hz : z ∈ X'.K.pts) :
    fderiv ℝ (fun v => (X'.K.type z).C.pr ((X'.K.type z).C.ψ v)) (uOf p₀ z).2 (derMap X'.𝓕.𝔅 X'.L p₀.1.2.2 z w.1.2.2).2 = 0 := by
  have hzp : z ∉ X'.B.punct := X'.K.notMem_punct hz (X'.K.self_mem hz)
  have h1 : HasDerivAt (fun t => (uOf (p t) z).2) (derMap X'.𝓕.𝔅 X'.L p₀.1.2.2 z w.1.2.2).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ (RN X'.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_uOf' hzp h0 hp)
  have hs : ∀ t, p t ∈ X'.O → (X'.K.type z).Sat (uOf (p t) z) _ := fun t ht => (ChartData.sat ht) z hz
  have h2 : (uOf p₀ z).2 ∈ (X'.K.type z).C.ψ.source := by rw [← h0]; exact (hs 0 hm.self_of_nhds).1
  have h3 : DifferentiableAt ℝ (fun v => (X'.K.type z).C.pr ((X'.K.type z).C.ψ v)) (uOf p₀ z).2 :=
    (X'.K.type z).C.pr.differentiableAt.comp _ (((X'.K.type z).C.smooth.contDiffAt ((X'.K.type z).C.ψ.open_source.mem_nhds h2)).differentiableAt (by simp))
  have h4 := h3.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by rw [h0])
  exact h4.unique ((hasDerivAt_const (0 : ℝ) (0 : RN (X'.K.type z).d)).congr_of_eventuallyEq (hm.mono fun t ht => (hs t ht).2.1))

end ChartData

/-! ## 2. Values and levels -/

section Lev

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} [Fintype W.Γ] {D₀ : PunctChoice W J a u} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {I : Type} [Fintype I] [DecidableEq I] {𝓁 𝓁u 𝓁v : FloorLevels W I}

/-- **The difference of the levels** of an element which is `ξ` with a shift off the trivial cylinders. -/
theorem levDiff_of_off (hu : 𝓁u.fl = 𝓁.fl) (hv : 𝓁v.fl = 𝓁.fl) (cu : 𝓁u.cyl = 𝓁.cyl) (cv : 𝓁v.cyl = 𝓁.cyl) {ξ : X.S → ℝ × (ι → ℝ)} {r : I → ℝ} {w : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ}
    (hw : ∀ y ∉ W.pts, y ∉ 𝓁.cyl → fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w = ξ y - (r (𝓁.fl y), 0)) (i : I) : levDiff 𝒜 h D₀ hℓ m 𝓁u 𝓁v i w = 𝓁u.lvl ξ i - 𝓁v.lvl ξ i := by
  rw [levDiff_apply, 𝓁u.lev_apply, 𝓁v.lev_apply]
  exact lvl_sub_eq hu hv cu cv hw i

end Lev

section Vel

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {X : ChartData δ} [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}

/-- The derivative of the values of the maps, in the variables of the floor. -/
theorem velVal_eq {v : X.Sp 0} {w : DomX X 𝒜 h} (hw : IsVarOf D₀ v w) (η : X.Srf.S → E2) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) :
    Perturbation.Change.velVal X v η y = cvT X.N (fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y w.2 + tanField (emC X.L) X.B.a X.B.u η y) :=
  (congrArg₂ (· + ·) (hw.2 y hy) (d_mapOf_centre 𝒜 h η hy)).trans (map_add (cvT X.N) _ _).symm

end Vel

/-! ## 3. The relation for all directions -/

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

/-- The special points are among the marked points of the glued surface. -/
theorem _root_.SFT.Perturbation.Change.special_subset_glVar {X X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change X X' hp' Φ₀)
    (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) : X.B.special ⊆ C.glIso.φ ⁻¹' {x | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z} := by
  rintro ⟨c, y⟩ hy
  have hem := Perturbation.Change.isEmpty_nodesB hN c
  obtain ⟨i, hi, -⟩ := C.exists_label hN hy
  have h1 : (surfZero (F := X.𝓕.T.F c) (Perturbation.Change.parO_centerB X c)).symm.φ y = (X.𝓕.T.F c).𝒟.proj ((X.𝓕.T.F c).c .exponential (X.𝓕.parO X.center c)) y :=
    (congrArg (surfZero (F := X.𝓕.T.F c) (Perturbation.Change.parO_centerB X c)).φ.symm (surfZero_proj (F := X.𝓕.T.F c) (Perturbation.Change.parO_centerB X c) y)).symm.trans ((surfZero (F := X.𝓕.T.F c) (Perturbation.Change.parO_centerB X c)).φ.symm_apply_apply _)
  have h2 : (C.pcIso c).φ y = (X'.𝓕.T.F (C.D.e c)).𝒟.proj ((X'.𝓕.T.F (C.D.e c)).c .exponential (X'.𝓕.parO p₀' (C.D.e c))) i.1 := by
    refine (congrArg (C.D.χ c).φ h1).trans ?_
    rw [← hi]; exact (C.D.start c).apply i
  obtain ⟨l, hl⟩ := mem_iUnion.1 i.2
  change (C.pcIso c).φ y ∈ ((X'.𝓕.T.F (C.D.e c)).surf .exponential (X'.𝓕.parO p₀' (C.D.e c))).Z
  rw [h2]
  exact Or.inl (mem_iUnion.2 ⟨l, mem_image_of_mem _ hl⟩)

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)

namespace CentreSetup

/-- **The derivative of the transition to the chart `X'`** at the centre `y`. -/
abbrev dtrG : S.T.i.X.Sp 0 →L[ℝ] X'.Sp 0 := scDeriv (E := S.T.i.X.Sp) (F := X'.Sp) (C.O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) C.f S.zc

/-- **The curves in smooth directions**: they are differentiable on the level `1`, and their images are curves in `X'` with the velocity `Df(q)`. -/
theorem exists_glCurve {q : S.Src 0} (hq : q ∈ S.Src.smooth) :
    ∃ (γ : ℝ → S.T.i.X.Sp 1) (γ' : S.T.i.X.Sp 1), S.T.i.X.Sp.toBase 1 (γ 0) = S.T.i.X.center ∧ HasDerivAt γ γ' 0 ∧ S.T.i.X.Sp.toBase 1 γ' = S.Dgc q ∧ (∀ᶠ t in 𝓝 (0 : ℝ), S.T.i.X.Sp.toBase 1 (γ t) ∈ S.T.i.X.O) ∧
      HasDerivAt (fun t => C.f (S.T.i.X.Sp.toBase 1 (γ t))) (S.dtrG C (S.Dgc q)) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), C.f (S.T.i.X.Sp.toBase 1 (γ t)) ∈ X'.O := by
  have := S.top; have := S.node; have := S.iface
  have hquad : ∀ p : S.Src 0, p ∈ kquad S.T.i.X S.𝒜 S.h := fun p m => isEmptyElim m
  have hW : IsOpen S.M.W := by
    obtain ⟨-, O, hO, e⟩ := S.M.relOpen
    rw [e, show O ∩ kquad S.T.i.X S.𝒜 S.h = O from inter_eq_left.2 fun p _ => hquad p]; exact hO
  have hs : S.Src.toBase 1 S.M.cen ∈ S.Src.smooth := by rw [S.M_cen]; exact kcen_mem_smooth
  obtain ⟨γ, γ', g1, g2, g3, g4⟩ := exists_curve (F := S.T.i.X.Sp) hW S.M.smooth_g S.M.cen_mem hs hq
  have h0 : S.T.i.X.Sp.toBase 1 (γ 0) = S.T.i.X.center := g2.trans (S.M.g_cen.trans S.centred)
  have hz : γ 0 = S.zc := S.T.i.X.Sp.toBase_injective 1 (h0.trans S.toBase_zc.symm)
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), S.T.i.X.Sp.toBase 1 (γ t) ∈ S.T.i.X.O := g1.mono fun t ht => by rw [ht.2]; exact (S.T.mem_chart_O.1 (S.M.maps_g ht.1)).choose
  have hO : C.O ∩ {p : S.T.i.X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} = C.O := inter_eq_left.2 fun p _ m => isEmptyElim m
  have hzO : S.T.i.X.Sp.toBase 1 S.zc ∈ C.O := by rw [S.toBase_zc]; exact C.tr.mem
  have hf : HasDerivAt (fun t => C.f (S.T.i.X.Sp.toBase 1 (γ t))) (S.dtrG C (S.Dgc q)) 0 := by
    have k1 := (C.tr.smooth.isSc1.isSc1With_scDeriv.hasFDerivWithinAt S.zc (by rw [ScBanach.mem_lvlSet, hO]; exact hzO)).hasFDerivAt (by
      change S.T.i.X.Sp.toBase 1 ⁻¹' _ ∈ _
      rw [hO]
      exact (C.tr.isOpen.preimage (S.T.i.X.Sp.toBase 1).continuous).mem_nhds hzO)
    have k2 := k1.comp_hasDerivAt_of_eq (0 : ℝ) g3 hz.symm
    refine (congrArg (fun z => HasDerivAt (fun t => C.f (S.T.i.X.Sp.toBase 1 (γ t))) (S.dtrG C z) 0) g4).mp k2
  have hpt : Tendsto (fun t => S.T.i.X.Sp.toBase 1 (γ t)) (𝓝 0) (𝓝 S.T.i.X.center) := h0 ▸ ((S.T.i.X.Sp.toBase 1).continuous.continuousAt.comp g3.continuousAt).tendsto
  refine ⟨γ, γ', h0, g3, g4, hm, hf, ?_⟩
  filter_upwards [hpt.eventually C.eventually_iso, hm] with t h1 h2
  obtain ⟨-, -, h3, -⟩ := h1 h2
  exact h3

/-- The component of the maps in the space of maps of `X'`. -/
def mapPart (X' : ChartData δ) : X'.Sp 0 →L[ℝ] (ZSp δ X'.hB X'.N) 0 :=
  (ContinuousLinearMap.snd ℝ (FloorNode X'.B → ℂ) ((ZSp δ X'.hB X'.N) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin X'.B.top → ℝ) ((FloorNode X'.B → ℂ) × (ZSp δ X'.hB X'.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ X'.𝓕.DefPar)

/-- The derivatives of the averages over the anchors are `0`, for all directions. -/
theorem anchors_glued (q : S.Src 0) (j : Fin (X'.B.top + 1)) : ∑ x ∈ X'.A.Υ j, (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 x (S.dtrG C (S.Dgc q)).1.2.2).1 = 0 := by
  let L : S.Src 0 →L[ℝ] ℝ := (∑ x ∈ X'.A.Υ j, ContinuousLinearMap.fst ℝ ℝ (RN X'.N) ∘L derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 x) ∘L mapPart X' ∘L S.dtrG C ∘L S.Dgc
  have hL : ∀ q, L q = ∑ x ∈ X'.A.Υ j, (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 x (S.dtrG C (S.Dgc q)).1.2.2).1 := fun q => by
    change (∑ x ∈ X'.A.Υ j, ContinuousLinearMap.fst ℝ ℝ (RN X'.N) ∘L derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 x) _ = _
    rw [ContinuousLinearMap.sum_apply]; rfl
  have h1 : ∀ q, L q = 0 := congrFun (Continuous.ext_on (S.Src.dense_smooth 0) L.continuous (continuous_const (y := (0 : ℝ))) fun q hq => by
    obtain ⟨γ, γ', a1, -, -, -, a5, a6⟩ := S.exists_glCurve C hq
    exact (hL q).trans (sum_anchors_eq_zero (p := fun t => C.f (S.T.i.X.Sp.toBase 1 (γ t))) (by change C.f _ = _; rw [a1, C.f_center]) a5 a6 j))
  rw [← hL, h1]

/-- The derivatives of the conditions of `X'` are `0`, for all directions. -/
theorem con_glued (q : S.Src 0) {z : (NodedSurface.sigma X'.Y).S} (hz : z ∈ X'.K.pts) :
    fderiv ℝ (fun v => (X'.K.type z).C.pr ((X'.K.type z).C.ψ v)) (uOf p₀' z).2 (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 z (S.dtrG C (S.Dgc q)).1.2.2).2 = 0 := by
  let L : S.Src 0 →L[ℝ] RN (X'.K.type z).d := fderiv ℝ (fun v => (X'.K.type z).C.pr ((X'.K.type z).C.ψ v)) (uOf p₀' z).2 ∘L ContinuousLinearMap.snd ℝ ℝ (RN X'.N) ∘L derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 z ∘L mapPart X' ∘L S.dtrG C ∘L S.Dgc
  have h1 : ∀ q, L q = 0 := congrFun (Continuous.ext_on (S.Src.dense_smooth 0) L.continuous (continuous_const (y := (0 : RN (X'.K.type z).d))) fun q hq => by
    obtain ⟨γ, γ', a1, -, -, -, a5, a6⟩ := S.exists_glCurve C hq
    exact con_eq_zero (p := fun t => C.f (S.T.i.X.Sp.toBase 1 (γ t))) (by change C.f _ = _; rw [a1, C.f_center]) a5 a6 hz)
  exact h1 q

/-- The derivatives of the conditions of `X'` on the `ℝ`-component at the points of the second kind are `0`, for all directions. -/
theorem lev_glued (q : S.Src 0) {z : (NodedSurface.sigma X'.Y).S} (hz : z ∈ X'.K.pts) (hl : (X'.K.type z).lev.isSome) : (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 z (S.dtrG C (S.Dgc q)).1.2.2).1 = 0 := by
  let L : S.Src 0 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (RN X'.N) ∘L derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 z ∘L mapPart X' ∘L S.dtrG C ∘L S.Dgc
  have h1 : ∀ q, L q = 0 := congrFun (Continuous.ext_on (S.Src.dense_smooth 0) L.continuous (continuous_const (y := (0 : ℝ))) fun q hq => by
    obtain ⟨γ, γ', a1, -, -, -, a5, a6⟩ := S.exists_glCurve C hq
    exact lev_eq_zero (p := fun t => C.f (S.T.i.X.Sp.toBase 1 (γ t))) (by change C.f _ = _; rw [a1, C.f_center]) a5 a6 hz hl)
  exact h1 q

/-- The points off the discs with their images. -/
def Corr : Type := {p : (NodedSurface.sigma X'.Y).S × S.T.i.X.Srf.S // Perturbation.Change.OffDiscs X' p.1 ∧ p.1 ∉ X'.B.punct ∧ C.glIso.φ p.2 = Perturbation.Change.toGl X' p₀' p.1}

/-- A point off the discs which is not a puncture corresponds to a point which is not special for the end system. -/
theorem Corr.notMem_pts (p : S.Corr C) : p.1.2 ∉ (endSystem δ S.T.i.X.hB).pts := fun h => by
  have := S.top; have := S.node; have := S.iface
  rcases (mem_pts_iff S.T.i.X.hB).1 h with h | h
  · exact p.2.2.1 ((C.punct_of_glIso p.2.1 p.2.2.2 S.T.i.X.nodalPts_eq_empty).2 h)
  · rw [S.T.i.X.nodalPts_eq_empty] at h; exact h

/-- `id × DΘ` in the coordinates of the first embedding. -/
def cvG (y : S.T.i.X.Srf.S) : (ℝ × (Fin S.T.i.X.N → ℝ)) →L[ℝ] ℝ × RN X'.N :=
  ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ C.Θ (mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB S.T.i.X.v₀ y).2)) ∘L (cvT S.T.i.X.N : (ℝ × (Fin S.T.i.X.N → ℝ)) →L[ℝ] ℝ × RN S.T.i.X.N)

theorem cvG_apply (y : S.T.i.X.Srf.S) (w : ℝ × (Fin S.T.i.X.N → ℝ)) : S.cvG C y w = ((cvT S.T.i.X.N w).1, fderiv ℝ C.Θ (mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB S.T.i.X.v₀ y).2 (cvT S.T.i.X.N w).2) := rfl

theorem cvG_shift (y : S.T.i.X.Srf.S) (r : ℝ) : S.cvG C y (r, 0) = (r, 0) := by
  rw [cvG_apply, cvT_apply]
  refine Prod.ext rfl ?_
  change fderiv ℝ C.Θ (mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB S.T.i.X.v₀ y).2 ((crdN S.T.i.X.N).symm 0) = 0
  rw [map_zero, map_zero]

set_option maxHeartbeats 800000 in
/-- **The derivative of the transition in the variables of the floor**, for all directions: `glDer(t) = DΘ (w₂ + T(a,u) η) + r ∂_a` at the points off the discs. -/
theorem exists_velocity_all [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] (hr : ∀ l, p₀'.1.1 l ≠ 0) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) (q : S.Src 0) :
    ∃ (r : ℝ) (η : S.T.i.X.Srf.S → E2), SmoothVectorField η ∧ (∀ x ∈ S.T.i.X.B.special, η x = 0) ∧
      IsDbar S.T.i.X.Srf.j η ((Complex.I / 2) • (S.T.i.X.𝓕.domainVar.A (S.var N q).1 - C.glVar.A (X'.glPar p₀' (S.dtrG C (S.Dgc q))))).val ∧
      ∀ p : S.Corr C, X'.glDer p₀' p.1.1 (S.dtrG C (S.Dgc q)) = S.cvG C p.1.2 (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) p.1.2 (S.var N q).2 + tanField (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u η p.1.2) + (r, 0) := by
  have := S.top; have := S.node; have := S.iface
  let U := S.T.i.X.𝓕.DefPar × NeckVars X'.𝓕 p₀'
  let B : U →ₗ[ℝ] Omega01 S.T.i.X.Srf.j := (Complex.I / 2) • ((S.T.i.X.𝓕.domainVar.A : _ →ₗ[ℝ] Omega01 S.T.i.X.Srf.j) ∘ₗ LinearMap.fst ℝ _ _ - (C.glVar.A : _ →ₗ[ℝ] Omega01 S.T.i.X.Srf.j) ∘ₗ LinearMap.snd ℝ _ _)
  let c : S.Corr C → (S.T.i.X.Srf.S → E2) →ₗ[ℝ] ℝ × RN X'.N := fun p => (S.cvG C p.1.2 : _ →ₗ[ℝ] ℝ × RN X'.N) ∘ₗ (S.T.i.X.Srf.d (ambMap (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) p.1.2 : E2 →ₗ[ℝ] ℝ × (Fin S.T.i.X.N → ℝ)) ∘ₗ LinearMap.proj p.1.2
  let s : S.Corr C → ℝ →ₗ[ℝ] ℝ × RN X'.N := fun _ => LinearMap.inl ℝ ℝ (RN X'.N)
  let d : S.Corr C → S.Src 0 →L[ℝ] ℝ × RN X'.N := fun p => glDerL p₀' p.1.1 ∘L S.dtrG C ∘L S.Dgc - S.cvG C p.1.2 ∘L fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) p.1.2 ∘L (ContinuousLinearMap.snd ℝ S.T.i.X.𝓕.DefPar _) ∘L S.var N
  let v : S.Src 0 →L[ℝ] U := ((ContinuousLinearMap.fst ℝ S.T.i.X.𝓕.DefPar _) ∘L S.var N).prod (X'.glPar p₀' ∘L S.dtrG C ∘L S.Dgc)
  have key : ∀ (A B' C' D' : ℝ × RN X'.N), A - B' = C' + D' ↔ A = B' + C' + D' := fun A B' C' D' => by rw [sub_eq_iff_eq_add', add_assoc]
  obtain ⟨r, η, ⟨k1, k2, k3⟩, k4⟩ := exists_vel_of_dense (Z₀ := S.T.i.X.B.special) S.T.i.X.finite_marked S.T.i.X.holFields_marked B c s d v (S.Src.dense_smooth 0) (fun q hq => by
    obtain ⟨γ, γ', a1, a2, a3, a4, a5, -⟩ := S.exists_glCurve C hq
    obtain ⟨r, η, k1, k2, k3, k4⟩ := C.exists_velocity_glued S.T.i.X.nodalPts_eq_empty hr S.top_eq a1 a2 a4 a5
    rw [a3, (hN q).1] at k3
    refine ⟨r, η, ⟨k1, k2, k3⟩, fun p => (key _ _ _ _).2 ?_⟩
    have h1 := k4 p.1.1 p.2.1 p.2.2.1 p.1.2 p.2.2.2
    have h2 : Perturbation.Change.velVal S.T.i.X (S.T.i.X.Sp.toBase 1 γ') η p.1.2 = cvT S.T.i.X.N (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) p.1.2 (S.var N q).2 + tanField (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u η p.1.2) := by
      rw [a3]; exact velVal_eq (hN q) η (Corr.notMem_pts S C p)
    rw [h2] at h1
    refine h1.trans ?_
    refine Eq.trans ?_ (congrArg (· + ((r, 0) : ℝ × RN X'.N)) (map_add (S.cvG C p.1.2) _ _))
    exact Prod.ext rfl (add_zero _).symm) q
  refine ⟨r, η, k1, k2, k3, fun p => ((key _ _ _ _).1 (k4 p)).trans ?_⟩
  exact congrArg (· + ((r, 0) : ℝ × RN X'.N)) (map_add (S.cvG C p.1.2) _ _).symm

/-! ## 4. The element of the glued family -/

/-- The value of the map of `X'` at a point off the discs is the point of `Q` of the building `y`. -/
theorem uOf_corr (hr : ∀ l, p₀'.1.1 l ≠ 0) (p : S.Corr C) : (uOf p₀' p.1.1).2 = X'.L.emb (S.T.i.X.B.u p.1.2) := by
  have := S.top; have := S.node; have := S.iface
  have h1 := (C.eventually_value S.T.i.X.nodalPts_eq_empty hr S.top_eq p.2.1 p.2.2.1 p.2.2.2).self_of_nhds S.T.i.X.center_mem
  rw [C.f_center, C.parAt_center, sub_self, (C.tendsto_bkB S.T.i.X.nodalPts_eq_empty p.1.2).1] at h1
  have h2 := congrArg Prod.snd h1
  have hp : p.1.2 ∉ S.T.i.X.B.punct := fun h => Corr.notMem_pts S C p ((mem_pts_iff S.T.i.X.hB).2 (Or.inl h))
  have h3 : (uOf S.T.i.X.center p.1.2).2 = S.T.i.X.L.emb (S.T.i.X.B.u p.1.2) := congrArg Prod.snd (S.T.i.X.h₀.1 _ hp)
  have h4 : (uOf p₀' p.1.1).2 = C.Θ (uOf S.T.i.X.center p.1.2).2 := h2
  rw [h4, h3, C.Θ_emb]

/-- A direction which satisfies the conditions of `X'` is tangent to the submanifold at the point. -/
theorem der_eq_zero (hr : ∀ l, p₀'.1.1 l ≠ 0) (q : S.Src 0) {ζ : ℝ × (Fin S.T.i.X.N → ℝ)} {r : ℝ} (p : S.Corr C) (hz : p.1.1 ∈ X'.K.pts) (h : X'.glDer p₀' p.1.1 (S.dtrG C (S.Dgc q)) = S.cvG C p.1.2 ζ + (r, 0))
    {v : E} (hv : ζ.2 = tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u p.1.2) v) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN (X'.K.type p.1.1).d) (X'.K.type p.1.1).H.h (S.T.i.X.B.u p.1.2) : E →L[ℝ] RN (X'.K.type p.1.1).d) v = 0 := by
  set y := S.T.i.X.B.u p.1.2 with hy
  have hp : p.1.2 ∉ S.T.i.X.B.punct := fun h => Corr.notMem_pts S C p ((mem_pts_iff S.T.i.X.hB).2 (Or.inl h))
  have e1 : (mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB S.T.i.X.v₀ p.1.2).2 = S.T.i.X.L.emb y := congrArg Prod.snd (S.T.i.X.h₀.1 _ hp)
  have e2 : (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 p.1.1 (S.dtrG C (S.Dgc q)).1.2.2).2 = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X'.N) X'.L.emb y : E →L[ℝ] RN X'.N) v := by
    have h1 := congrArg Prod.snd h
    have h2 : (X'.glDer p₀' p.1.1 (S.dtrG C (S.Dgc q))).2 = (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 p.1.1 (S.dtrG C (S.Dgc q)).1.2.2).2 := add_zero _
    have h3 : (S.cvG C p.1.2 ζ + ((r, 0) : ℝ × RN X'.N)).2 = fderiv ℝ C.Θ (mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB S.T.i.X.v₀ p.1.2).2 ((crdN S.T.i.X.N).symm ζ.2) := add_zero _
    rw [h2, h3, e1, hv, fderiv_tanMap C.smooth_Θ C.Θ_emb] at h1
    exact h1.trans ((congrArg _ (tanMap_emC X' y v)).trans ((crdN X'.N).symm_apply_apply _))
  have h1 := S.con_glued C q hz
  rw [e2, S.uOf_corr C hr p] at h1
  have hs : X'.L.emb y ∈ (X'.K.type p.1.1).C.ψ.source := by rw [← S.uOf_corr C hr p]; exact ((ChartData.sat hp') p.1.1 hz).1
  have h3 : DifferentiableAt ℝ (fun v => (X'.K.type p.1.1).C.pr ((X'.K.type p.1.1).C.ψ v)) (X'.L.emb y) :=
    (X'.K.type p.1.1).C.pr.differentiableAt.comp _ (((X'.K.type p.1.1).C.smooth.contDiffAt ((X'.K.type p.1.1).C.ψ.open_source.mem_nhds hs)).differentiableAt (by simp))
  have h4 := (h3.hasFDerivAt.hasMFDerivAt.comp y ((X'.L.smooth y).mdifferentiableAt (by simp)).hasMFDerivAt)
  have h5 : (X'.K.type p.1.1).H.h =ᶠ[𝓝 y] (fun v => (X'.K.type p.1.1).C.pr ((X'.K.type p.1.1).C.ψ v)) ∘ X'.L.emb := by
    filter_upwards [(X'.L.smooth y).continuousAt.preimage_mem_nhds ((X'.K.type p.1.1).C.ψ.open_source.mem_nhds hs)] with z hz
    exact ((X'.K.type p.1.1).C.pr_emb z hz).2.symm
  exact (congrArg (fun T : E →L[ℝ] RN (X'.K.type p.1.1).d => T v) (h4.congr_of_eventuallyEq h5).mfderiv).trans h1

variable {𝓁 : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1))} (hfl : 𝓁.fl = S.T.i.X.floorLev.fl) (hcyl : 𝓁.cyl = S.T.i.X.floorLev.cyl)
  {P : Type} [Fintype P] {N' : P → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)]
  {𝒦 : PointCon 𝓁 (Fin S.T.i.X.N) P N'} (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u)
  {𝓁u 𝓁v : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1))}

/-- **The anchors of a floor of the glued building are those of the floor `j` of `X'`.** -/
def AnchorsFrom (𝓁' : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1))) (i : Fin (S.T.i.X.B.top + 1)) (j : Fin (X'.B.top + 1)) : Prop :=
  ∃ σ : (NodedSurface.sigma X'.Y).S → S.T.i.X.Srf.S, BijOn σ (X'.A.Υ j) (𝓁'.Υ i) ∧ ∀ x ∈ X'.A.Υ j, C.glIso.φ (σ x) = Perturbation.Change.toGl X' p₀' x

/-- **The constraints at the points off the trivial cylinders are those of `X'`**: such a point corresponds to a point `z` of `X'`, and `L` is `0` on the vectors which are tangent to the submanifold at `z`. -/
def ConFrom (𝒦 : PointCon 𝓁 (Fin S.T.i.X.N) P N') : Prop := ∀ p, 𝒦.pt p ∉ 𝓁.cyl → ∃ z ∈ X'.K.pts, C.glIso.φ (𝒦.pt p) = Perturbation.Change.toGl X' p₀' z ∧
  ∀ (s : ℝ) (v : E), (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN (X'.K.type z).d) (X'.K.type z).H.h (S.T.i.X.B.u (𝒦.pt p)) : E →L[ℝ] RN (X'.K.type z).d) v = 0 → 𝒦.L p (s, tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u (𝒦.pt p)) v) = 0

/-- **The constraints at the points on trivial cylinders outside of `K`**: such a point corresponds to a point `z` of the second kind of `X'`, the anchors of its floor are those of the floor of `z` in `X'`, and `L` is `0` on the vectors which are tangent to the submanifold at `z` and have the `ℝ`-component `0`. -/
def ConFromCyl (𝒦 : PointCon 𝓁 (Fin S.T.i.X.N) P N') (K : Set S.T.i.X.Srf.S) : Prop := ∀ p, 𝒦.pt p ∈ 𝓁.cyl → 𝒦.pt p ∉ K → ∃ z ∈ X'.K.pts, (X'.K.type z).lev.isSome ∧ S.AnchorsFrom C 𝓁 (𝓁.fl (𝒦.pt p)) (flo X'.hB z) ∧
  C.glIso.φ (𝒦.pt p) = Perturbation.Change.toGl X' p₀' z ∧ ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN (X'.K.type z).d) (X'.K.type z).H.h (S.T.i.X.B.u (𝒦.pt p)) : E →L[ℝ] RN (X'.K.type z).d) v = 0 → 𝒦.L p (0, tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u (𝒦.pt p)) v) = 0

variable {S C} in
/-- The levels at the anchors of the floor `j`. -/
theorem AnchorsFrom.lvl_eq {𝓁' : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1))} {i : Fin (S.T.i.X.B.top + 1)} {j : Fin (X'.B.top + 1)} (h : S.AnchorsFrom C 𝓁' i j) (q : S.Src 0) {ξ : S.T.i.X.Srf.S → ℝ × (Fin S.T.i.X.N → ℝ)} {r : ℝ}
    (hξ : ∀ p : S.Corr C, X'.glDer p₀' p.1.1 (S.dtrG C (S.Dgc q)) = S.cvG C p.1.2 (ξ p.1.2) + (r, 0)) : 𝓁'.lvl ξ i = X'.shDer p₀'.1.1 j (S.dtrG C (S.Dgc q)).1.1 - r := by
  obtain ⟨σ, h1, h2⟩ := h
  have h3 : ∀ x ∈ X'.A.Υ j, (ξ (σ x)).1 = (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 x (S.dtrG C (S.Dgc q)).1.2.2).1 + (X'.shDer p₀'.1.1 j (S.dtrG C (S.Dgc q)).1.1 - r) := fun x hx => by
    have k1 := special_off (X := X') (c := x.1) (v := x.2) (Or.inr ⟨j, hx⟩)
    have k2 := congrArg Prod.fst (hξ ⟨(x, σ x), k1.1, k1.2, h2 x hx⟩)
    have k3 : (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 x (S.dtrG C (S.Dgc q)).1.2.2).1 + X'.shDer p₀'.1.1 (flo X'.hB x) (S.dtrG C (S.Dgc q)).1.1 = (ξ (σ x)).1 + r := k2
    rw [show flo X'.hB x = j from Fin.ext (X'.A.floor j x hx)] at k3
    linarith
  have h4 : ∑ x ∈ X'.A.Υ j, (ξ (σ x)).1 = ∑ y ∈ 𝓁'.Υ i, (ξ y).1 := Finset.sum_nbij σ (fun x hx => h1.mapsTo hx) h1.injOn h1.surjOn fun _ _ => rfl
  have h5 : (X'.A.Υ j).card = (𝓁'.Υ i).card := Finset.card_nbij σ (fun x hx => h1.mapsTo hx) h1.injOn h1.surjOn
  have hc : ((𝓁'.Υ i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (𝓁'.nonempty i))
  rw [FloorLevels.lvl, ← h4, Finset.sum_congr rfl h3, Finset.sum_add_distrib, S.anchors_glued C q j, zero_add, Finset.sum_const, nsmul_eq_mul, h5, inv_mul_cancel_left₀ hc]

set_option maxHeartbeats 800000 in
include hcyl in
/-- **The relation at a point near a building with several floors**, with a shift also on a part of the trivial cylinders. Let `t = Df(q)` be the derivative of the transition in the direction `q`, and let `𝓁'` have the floors of `𝓁`, with `𝓁'.cyl` a part of the trivial cylinders of `y`. Then there is an element `w₁` of the
glued family with the variation `dR + i dϑ, dv` of the glued surface in the direction `t`, which is related to the variables `w₂` of `q` in the chart centred at `y`; the common shift is on all components off `𝓁'.cyl`. It satisfies the constraints and has the level `0`. At the points off the discs and off `𝓁'.cyl`
its value is the derivative of the glued map in the direction `t`, with the shift `-ds_j(ṙ)` if `𝓁` has the anchors of the floor `j` of `X'`. A vector field on a trivial cylinder is used only on `𝓁'.cyl`. -/
theorem exists_related_glued_on {𝓁' : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1))} (hfl' : 𝓁'.fl = 𝓁.fl) (hsub : 𝓁'.cyl ⊆ 𝓁.cyl) [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] (hr : ∀ l, p₀'.1.1 l ≠ 0) (hP : ∀ p, 𝒦.pt p ∉ S.T.i.X.B.special) (ht : 𝒦.IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u)
    (h1 : ∀ p p', 𝒦.pt p ∈ 𝓁'.cyl → 𝒦.pt p' ∈ connectedComponent (𝒦.pt p) → p' = p) (hK : S.ConFrom C 𝒦) (hK' : S.ConFromCyl C 𝒦 𝓁'.cyl) (hu : 𝓁u.fl = 𝓁.fl) (hv : 𝓁v.fl = 𝓁.fl) (cu : 𝓁u.cyl = 𝓁.cyl) (cv : 𝓁v.cyl = 𝓁.cyl)
    {i : Fin (S.T.i.X.B.top + 1)} {ju jv : Fin (X'.B.top + 1)} (hAu : S.AnchorsFrom C 𝓁u i ju) (hAv : S.AnchorsFrom C 𝓁v i jv) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) (q : S.Src 0) :
    ∃ w₁ : NeckVars X'.𝓕 p₀' × Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2), w₁.1 = X'.glPar p₀' (S.dtrG C (S.Dgc q)) ∧
      IsRelated S.𝒜 S.h D₀' S.D₀ (le_refl 2) 0 S.T.i.X.B.special C.glVar S.T.i.X.𝓕.domainVar 𝓁' w₁ (S.var N q) 1 ∧ 𝒦.con 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) w₁.2 = 0 ∧
      𝓁.lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) w₁.2 = 0 ∧
      levDiff S.𝒜 S.h D₀' (le_refl 2) 0 𝓁u 𝓁v i w₁.2 = X'.shDer p₀'.1.1 ju (S.dtrG C (S.Dgc q)).1.1 - X'.shDer p₀'.1.1 jv (S.dtrG C (S.Dgc q)).1.1 ∧
      ∃ r' : Fin (S.T.i.X.B.top + 1) → ℝ, (∀ i j, S.AnchorsFrom C 𝓁 i j → r' i = -X'.shDer p₀'.1.1 j (S.dtrG C (S.Dgc q)).1.1) ∧ ∀ p : S.Corr C, p.1.2 ∉ 𝓁'.cyl → S.cvG C p.1.2 (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) p.1.2 w₁.2) = X'.glDer p₀' p.1.1 (S.dtrG C (S.Dgc q)) + (r' (𝓁.fl p.1.2), 0) := by
  have := S.top; have := S.node; have := S.iface
  obtain ⟨r, η, k1, k2, k3, k4⟩ := S.exists_velocity_all C hr hN q
  let ξ : S.T.i.X.Srf.S → ℝ × (Fin S.T.i.X.N → ℝ) := fun y => fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) y (S.var N q).2 + tanField (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u η y
  have hW0 : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special := S.T.i.X.pts_subset_specialPts
  have hWg := hW0.trans (C.special_subset_glVar S.T.i.X.nodalPts_eq_empty)
  have hKξ : ∀ p, 𝒦.pt p ∉ 𝓁'.cyl → 𝒦.L p (ξ (𝒦.pt p) - (𝓁.lvl ξ (𝓁.fl (𝒦.pt p)), 0)) = 0 := fun p hp => by
    have key : ∀ (z : (NodedSurface.sigma X'.Y).S) (hz : z ∈ X'.K.pts) (b1 : C.glIso.φ (𝒦.pt p) = Perturbation.Change.toGl X' p₀' z), ∃ v : E, ξ (𝒦.pt p) = ((ξ (𝒦.pt p)).1, tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u (𝒦.pt p)) v) ∧
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN (X'.K.type z).d) (X'.K.type z).H.h (S.T.i.X.B.u (𝒦.pt p)) : E →L[ℝ] RN (X'.K.type z).d) v = 0 ∧ (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 z (S.dtrG C (S.Dgc q)).1.2.2).1 + X'.shDer p₀'.1.1 (flo X'.hB z) (S.dtrG C (S.Dgc q)).1.1 = (ξ (𝒦.pt p)).1 + r := fun z hz b1 => by
      have k5 := special_off (X := X') (c := z.1) (v := z.2) (Or.inl hz)
      let c : S.Corr C := ⟨(z, 𝒦.pt p), k5.1, k5.2, b1⟩
      have hoff := Corr.notMem_pts S C c
      obtain ⟨v, hv⟩ := exists_aP S.𝒜 (S.T.i.X.B.u (𝒦.pt p)) (ξ (𝒦.pt p))
      have e3 : S.𝒜.aP (emC S.T.i.X.L (S.T.i.X.B.u (𝒦.pt p))) (ξ (𝒦.pt p)) = ξ (𝒦.pt p) :=
        (map_add _ _ _).trans (congrArg₂ (· + ·) (aP_fullEv S.𝒜 S.h (le_refl 2) 0 S.D₀ (S.var N q).2 hoff) (aP_tanField S.h hoff))
      rw [e3] at hv
      exact ⟨v, hv, S.der_eq_zero C hr q c hz (k4 c) (congrArg Prod.snd hv), congrArg Prod.fst (k4 c)⟩
    by_cases hc : 𝒦.pt p ∈ 𝓁.cyl
    · obtain ⟨z, hz, b0, b1, b2, b3⟩ := hK' p hc hp
      obtain ⟨v, hv, h2, h3⟩ := key z hz b2
      have hv2 : (ξ (𝒦.pt p)).2 = tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u (𝒦.pt p)) v := congrArg Prod.snd hv
      have h4 := b1.lvl_eq q (ξ := ξ) k4
      rw [S.lev_glued C q hz b0, zero_add] at h3
      have h5 : (ξ (𝒦.pt p)).1 - 𝓁.lvl ξ (𝓁.fl (𝒦.pt p)) = 0 := by rw [h4, h3]; ring
      have h6 : ξ (𝒦.pt p) - (𝓁.lvl ξ (𝓁.fl (𝒦.pt p)), 0) = (0, tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u (𝒦.pt p)) v) := Prod.ext h5 ((sub_zero _).trans hv2)
      rw [h6]; exact b3 v h2
    · obtain ⟨z, hz, b1, b2⟩ := hK p hc
      obtain ⟨v, hv, h2, -⟩ := key z hz b1
      have hv2 : (ξ (𝒦.pt p)).2 = tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u (𝒦.pt p)) v := congrArg Prod.snd hv
      have h6 : ξ (𝒦.pt p) - (𝓁.lvl ξ (𝓁.fl (𝒦.pt p)), 0) = ((ξ (𝒦.pt p)).1 - 𝓁.lvl ξ (𝓁.fl (𝒦.pt p)), tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u (𝒦.pt p)) v) := Prod.ext rfl ((sub_zero _).trans hv2)
      rw [h6]; exact b2 _ v h2
  have hF : ∀ p, 𝒦.pt p ∈ 𝓁'.cyl → ∀ v : E2, ∃ F : S.T.i.X.Srf.S → E2, SmoothVectorField F ∧ (∀ x ∈ S.T.i.X.B.special, F x = 0) ∧ IsDbar S.T.i.X.Srf.j F (0 : Omega01 S.T.i.X.Srf.j).val ∧ F (𝒦.pt p) = v ∧ (∀ q ≠ p, F (𝒦.pt q) = 0) ∧ ∀ y ∉ 𝓁'.cyl, F y = 0 := fun p hp v => by
    have hp' : S.T.i.X.B.IsTrivialCyl (𝒦.pt p) := by have h := hsub hp; rw [hcyl] at h; exact h
    obtain ⟨F, a1, a2, a3, a4, a5⟩ := hp'.exists_holField (hP p) v
    refine ⟨F, a1, a2, a3, a4, fun q hq => a5 _ fun h => hq (h1 p q hp h), fun y hy => a5 y fun h => hy (𝓁'.cyl_clopen.connectedComponent_subset hp h)⟩
  obtain ⟨w₁, b1, b2, b3, b4, b5⟩ := exists_related_con_on (𝓁 := 𝓁) (𝓁' := 𝓁') (D₀ := D₀') (𝒦 := 𝒦) (𝒱₁ := C.glVar) (𝒱₂ := S.T.i.X.𝓕.domainVar) hfl' hsub S.𝒪.hasOrbitEnds hWg pts_subset_marked hW0 ht (S.var N q) (X'.glPar p₀' (S.dtrG C (S.Dgc q))) k1 k2 k3 (ξ := ξ) (fun _ _ => rfl) hKξ hF
  refine ⟨w₁, b1, b2, b3, b4, ?_, fun j => -(r + 𝓁.lvl ξ j), fun i j hA => ?_, fun p hp => ?_⟩
  · have e1 := hAu.lvl_eq q (ξ := ξ) k4
    have e2 := hAv.lvl_eq q (ξ := ξ) k4
    refine (levDiff_of_off (ξ := ξ) (r := 𝓁.lvl ξ) hu hv cu cv (fun y h1 h2 => b5 y h1 fun h => h2 (hsub h)) i).trans ((congrArg₂ (· - ·) e1 e2).trans ?_)
    exact sub_sub_sub_cancel_right _ _ _
  · have e1 := hA.lvl_eq q (ξ := ξ) k4
    change -(r + 𝓁.lvl ξ i) = _
    rw [e1]; ring
  · rw [b5 _ (Corr.notMem_pts S C p) hp, map_sub, k4 p]
    have e1 := S.cvG_shift C p.1.2 (𝓁.lvl ξ (𝓁.fl p.1.2))
    rw [e1]
    refine Prod.ext ?_ ?_
    · change _ - 𝓁.lvl ξ (𝓁.fl p.1.2) = _ + r + -(r + 𝓁.lvl ξ (𝓁.fl p.1.2)); ring
    · change _ - (0 : RN X'.N) = _ + 0 + 0; rw [sub_zero, add_zero, add_zero]

include hcyl in
/-- **The relation at a point near a building with several floors.** Let `t = Df(q)` be the derivative of the transition in the direction `q`. Then there is an element `w₁` of the glued family with the variation `dR + i dϑ, dv` of the glued surface in the direction `t`, which is related to the variables `w₂` of `q` in the chart
centred at `y`. It satisfies the constraints and has the level `0`. At the points off the discs and off the trivial cylinders its value is the derivative of the glued map in the direction `t`, up to a common shift, and the difference of the levels at the anchors of the floors `j_u`, `j_v` is `ds_{j_u}(ṙ) - ds_{j_v}(ṙ)`. -/
theorem exists_related_glued [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] (hr : ∀ l, p₀'.1.1 l ≠ 0) (hP : ∀ p, 𝒦.pt p ∉ S.T.i.X.B.special) (ht : 𝒦.IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u)
    (h1 : ∀ p p', 𝒦.pt p ∈ 𝓁.cyl → 𝒦.pt p' ∈ connectedComponent (𝒦.pt p) → p' = p) (hK : S.ConFrom C 𝒦) (hu : 𝓁u.fl = 𝓁.fl) (hv : 𝓁v.fl = 𝓁.fl) (cu : 𝓁u.cyl = 𝓁.cyl) (cv : 𝓁v.cyl = 𝓁.cyl)
    {i : Fin (S.T.i.X.B.top + 1)} {ju jv : Fin (X'.B.top + 1)} (hAu : S.AnchorsFrom C 𝓁u i ju) (hAv : S.AnchorsFrom C 𝓁v i jv) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) (q : S.Src 0) :
    ∃ w₁ : NeckVars X'.𝓕 p₀' × Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2), w₁.1 = X'.glPar p₀' (S.dtrG C (S.Dgc q)) ∧
      IsRelated S.𝒜 S.h D₀' S.D₀ (le_refl 2) 0 S.T.i.X.B.special C.glVar S.T.i.X.𝓕.domainVar 𝓁 w₁ (S.var N q) 1 ∧ 𝒦.con 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) w₁.2 = 0 ∧
      𝓁.lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) w₁.2 = 0 ∧
      levDiff S.𝒜 S.h D₀' (le_refl 2) 0 𝓁u 𝓁v i w₁.2 = X'.shDer p₀'.1.1 ju (S.dtrG C (S.Dgc q)).1.1 - X'.shDer p₀'.1.1 jv (S.dtrG C (S.Dgc q)).1.1 ∧
      ∃ r' : Fin (S.T.i.X.B.top + 1) → ℝ, (∀ i j, S.AnchorsFrom C 𝓁 i j → r' i = -X'.shDer p₀'.1.1 j (S.dtrG C (S.Dgc q)).1.1) ∧ ∀ p : S.Corr C, p.1.2 ∉ 𝓁.cyl → S.cvG C p.1.2 (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) p.1.2 w₁.2) = X'.glDer p₀' p.1.1 (S.dtrG C (S.Dgc q)) + (r' (𝓁.fl p.1.2), 0) :=
  S.exists_related_glued_on C hcyl D₀' rfl subset_rfl hr hP ht h1 hK (fun p h h' => absurd h h') hu hv cu cv hAu hAv hN q

include hcyl in
/-- **The relation with `t = 0`**: the common shift is on all components of `y`, also on the trivial cylinders, and no vector field on a trivial cylinder is used. At all points off the discs the value of `w₁` is the derivative of the glued map in the direction `t`, with the shift `-ds_j(ṙ)`, if `𝓁` has the anchors
of the floor `j` of `X'`. -/
theorem exists_related_glued_zero [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] (hr : ∀ l, p₀'.1.1 l ≠ 0) (hP : ∀ p, 𝒦.pt p ∉ S.T.i.X.B.special) (ht : 𝒦.IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u)
    (hK : S.ConFrom C 𝒦) (hK' : S.ConFromCyl C 𝒦 ∅) (hu : 𝓁u.fl = 𝓁.fl) (hv : 𝓁v.fl = 𝓁.fl) (cu : 𝓁u.cyl = 𝓁.cyl) (cv : 𝓁v.cyl = 𝓁.cyl)
    {i : Fin (S.T.i.X.B.top + 1)} {ju jv : Fin (X'.B.top + 1)} (hAu : S.AnchorsFrom C 𝓁u i ju) (hAv : S.AnchorsFrom C 𝓁v i jv) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) (q : S.Src 0) :
    ∃ w₁ : NeckVars X'.𝓕 p₀' × Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2), w₁.1 = X'.glPar p₀' (S.dtrG C (S.Dgc q)) ∧
      IsRelated S.𝒜 S.h D₀' S.D₀ (le_refl 2) 0 S.T.i.X.B.special C.glVar S.T.i.X.𝓕.domainVar 𝓁 w₁ (S.var N q) 0 ∧ 𝒦.con 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) w₁.2 = 0 ∧
      𝓁.lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) w₁.2 = 0 ∧
      levDiff S.𝒜 S.h D₀' (le_refl 2) 0 𝓁u 𝓁v i w₁.2 = X'.shDer p₀'.1.1 ju (S.dtrG C (S.Dgc q)).1.1 - X'.shDer p₀'.1.1 jv (S.dtrG C (S.Dgc q)).1.1 ∧
      ∃ r' : Fin (S.T.i.X.B.top + 1) → ℝ, (∀ i j, S.AnchorsFrom C 𝓁 i j → r' i = -X'.shDer p₀'.1.1 j (S.dtrG C (S.Dgc q)).1.1) ∧
        ∀ p : S.Corr C, S.cvG C p.1.2 (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) p.1.2 w₁.2) = X'.glDer p₀' p.1.1 (S.dtrG C (S.Dgc q)) + (r' (𝓁.fl p.1.2), 0) := by
  obtain ⟨w₁, b1, b2, b3, b4, b5, r', b6, b7⟩ := S.exists_related_glued_on C hcyl D₀' (𝓁' := 𝓁.dropCyl) rfl (empty_subset _) hr hP ht (fun p _ h => absurd h (notMem_empty _)) hK hK' hu hv cu cv hAu hAv hN q
  exact ⟨w₁, b1, b2.of_dropCyl, b3, b4, b5, r', b6, fun p => b7 p (notMem_empty _)⟩

include hfl hcyl in
/-- **The condition `HasLevelDiff`** for the element `x` of the chart centred at `y` with the variables of the direction `q`. -/
theorem hasLevelDiff_glued [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] (hr : ∀ l, p₀'.1.1 l ≠ 0) (hP : ∀ p, 𝒦.pt p ∉ S.T.i.X.B.special) (ht : 𝒦.IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u)
    (h1 : ∀ p p', 𝒦.pt p ∈ 𝓁.cyl → 𝒦.pt p' ∈ connectedComponent (𝒦.pt p) → p' = p) (hK : S.ConFrom C 𝒦) (hu : 𝓁u.fl = 𝓁.fl) (hv : 𝓁v.fl = 𝓁.fl) (cu : 𝓁u.cyl = 𝓁.cyl) (cv : 𝓁v.cyl = 𝓁.cyl)
    {i : Fin (S.T.i.X.B.top + 1)} {ju jv : Fin (X'.B.top + 1)} (hAu : S.AnchorsFrom C 𝓁u i ju) (hAv : S.AnchorsFrom C 𝓁v i jv) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) (q : S.Src 0)
    {x : CutKer S.c} (hx : S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl x) = S.var N q) :
    S.HasLevelDiff C.glVar 𝒦 D₀' 𝓁u 𝓁v i x (X'.shDer p₀'.1.1 ju (S.dtrG C (S.Dgc q)).1.1 - X'.shDer p₀'.1.1 jv (S.dtrG C (S.Dgc q)).1.1) := by
  obtain ⟨w₁, -, b2, b3, b4, b5, -⟩ := S.exists_related_glued C hcyl D₀' hr hP ht h1 hK hu hv cu cv hAu hAv hN q
  exact ⟨w₁, by rw [hx]; exact b2.congr hfl hcyl, b3, Or.inr b4, b5⟩

end CentreSetup

end All

end SFT
