import SFT.Orientation.BreakRelated
import SFT.Orientation.CentreGlue
import SFT.Orientation.CrossChange
import SFT.Orientation.BreakLevels

/-!
# The derivative of the change of the charts and the difference of the levels

Sources: Y. Eliashberg, A. Givental, H. Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, Section 1.8; J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Section 18.3 and Lecture 11.1.

`T` is a chart near a building `w` with several floors, `y` is an object near `w` with one floor and without nodes, and `S` are the choices in a chart centred at `y`. Let `T_y`, `T'_y` be the tangent spaces at `y` in the two charts, and `α : T'_y ≅ X₁` an isomorphism.

* `IsIdOf`: the isomorphism `Φ₀` of the buildings over `y` is the identity of `y`.
* **`dtrG_tanChange`**: the derivative of the transition to `T` is the change of the charts of the tangent spaces.
* **`exists_isCorr`**: the variables of the chart at `y` and the variables of the true derivative differ by a unipotent isomorphism `P`, which acts trivially on the orientations of the operator of the floor.
* **`exists_glue_corr`**: so `P ∘ a`, with `a = brkA`, takes the reading of the orientation at `y` to the orientation of the operator of the floor.
* `shDer_succ`: the difference of the shifts of two neighbouring floors is `φ'(r_l) ṙ_l`.
* **`hasLevelDiff_brk`**, **`hasLevelDiff_iface`**: the condition `HasLevelDiff` for the element `P (a v)`, for all `v`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.Neck GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory Polyfold.GCT
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

universe u

section Unit

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {x : Obj} (hx : X.src (X.unit x) = x) (hx' : X.tgt (X.unit x) = x) (hs : x ∈ X.PObj.smoothSet) (p p' : ChartPoint B x)

/-- Near a unit the morphisms of its sheet are units. -/
private theorem eventually_tgt_unit_aux (x : Obj) : ∀ᶠ y in 𝓝 x, X.tgt ((X.sheetAt (X.unit x)).srcInv y) = y := by
  have h1 : ∀ᶠ y in 𝓝 x, X.unit y ∈ (X.sheetAt (X.unit x)).carrier := X.continuous_unit.continuousAt.eventually ((X.sheetAt (X.unit x)).isScDiffeoOn_src.isOpen_source.mem_nhds (X.mem_sheetAt _))
  filter_upwards [h1] with y hy
  have h2 := (X.sheetAt (X.unit x)).isScDiffeoOn_src.left_inv _ hy
  rw [X.src_unit] at h2
  rw [h2, X.tgt_unit]

/-- **`Tσ` for a unit `σ`** is the change of the charts. -/
private theorem crossT_unit_aux (v : ↥p.T) : (crossT E (X.unit x) hx hx' hs hs p p' v : p'.c.φ.model.E 0) = p.transferT p' v := by
  refine crossT_eq_scDeriv E (X.unit x) hx hx' hs hs p p' (p.baseRet p').relOpen (p.isSc1_transition p') ?_ v
  filter_upwards [eventually_tgt_unit_aux (X := X) x, p.c.φ.isOpen_source.eventually_mem p.mem_source, p'.c.φ.isOpen_source.eventually_mem p'.mem_source] with y h1 h2 h3
  have h4 : p.c.φ y ∈ (p.baseRet p').retract := by rw [p.baseRet_retract p']; exact p.c.φ.mem_overlap p'.c.φ h2 h3
  refine ⟨(p.baseRet p').retract_subset h4, ?_⟩
  rw [h1]
  change _ = p.c.φ.transition p'.c.φ (p.baseRet p' (p.c.φ y))
  rw [(p.baseRet p').apply_eq_self_of_mem_retract h4, p.c.φ.transition_apply p'.c.φ h2]

end Unit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Units, and the shifts of neighbouring floors -/

/-- **The difference of the shifts of two neighbouring floors** has the derivative `φ'(r_l) ṙ_l`, `φ` the gluing profile. -/
theorem ChartData.shDer_succ (X : ChartData δ) {r : Fin X.B.top → ℝ} (hr : ∀ l, r l ≠ 0) (l : Fin X.B.top) (w : Fin X.B.top → ℝ) :
    X.shDer r l.succ w - X.shDer r l.castSucc w = deriv expProfile (r l) * w l := by
  have h0 : DifferentiableAt ℝ expProfile (r l) := ((Real.differentiable_exp _).comp (r l) (differentiableAt_inv (hr l))).sub_const _
  have h1 : (fun r : Fin X.B.top → ℝ => gluedShift r l.succ) =ᶠ[𝓝 r] fun r => gluedShift r l.castSucc + expProfile (r l) := by
    filter_upwards [(continuous_apply l).continuousAt.eventually_ne (hr l)] with r' h
    exact (gluedShift_succ (r := r') l).2 h
  have h2 : HasFDerivAt (fun r : Fin X.B.top → ℝ => expProfile (r l)) (deriv expProfile (r l) • (ContinuousLinearMap.proj l : (Fin X.B.top → ℝ) →L[ℝ] ℝ)) r :=
    HasDerivAt.comp_hasFDerivAt (h₂ := expProfile) (f := fun r : Fin X.B.top → ℝ => r l) r h0.hasDerivAt (ContinuousLinearMap.proj l : (Fin X.B.top → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have h3 := ((((differentiableAt_gluedShift hr l.castSucc).hasFDerivAt.add h2).congr_of_eventuallyEq h1).fderiv)
  have h4 := DFunLike.congr_fun h3 w
  change X.shDer r l.succ w = X.shDer r l.castSucc w + deriv expProfile (r l) * w l at h4
  rw [h4, add_sub_cancel_left]

/-- **An isomorphism which acts trivially on orientations**, in other variables. -/
theorem exists_glue_transport {E₀ E₁ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀]
    {T : FredholmOp E₀ F₀} {R : FredholmOp E₁ F₀} {A : E₀ ≃L[ℝ] E₁} {U : E₀ ≃L[ℝ] E₀} {P : E₁ ≃L[ℝ] E₁} (k0 : Orientation.Near A (ContinuousLinearEquiv.refl ℝ F₀) T R) (h1 : Orientation.Near U (ContinuousLinearEquiv.refl ℝ F₀) T T) (h2 : ∀ r, glue h1 r = r)
    (e : ∀ q, P (A q) = A (U q)) : ∃ hP : Orientation.Near P (ContinuousLinearEquiv.refl ℝ F₀) R R, ∀ r, glue hP r = r := by
  have k1 := h1.trans k0
  have e1 : ∀ v, A (U (A.symm v)) = P v := fun v => by rw [← e, A.apply_symm_apply]
  have hP : Orientation.Near P (ContinuousLinearEquiv.refl ℝ F₀) R R := near_congr₂ (k0.symm.trans k1) e1 fun _ => rfl
  refine ⟨hP, fun r => ?_⟩
  have e2 : glue hP r = glue (k0.symm.trans k1) r := Orientation.glue_congr _ _ (fun v => (e1 v).symm) (fun _ => rfl) r
  rw [e2, ← glue_glue k0.symm k1 (k0.symm.trans k1), ← glue_glue h1 k0 k1, h2, glue_glue k0.symm k0 (k0.symm.trans k0)]
  exact (Orientation.glue_congr _ (near_of_eq fun _ => rfl) (fun q => A.apply_symm_apply q) (fun _ => rfl) r).trans (glue_refl _ r)

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y w : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy)

/-- `crossT_eq_change` for a morphism between given objects. -/
private theorem crossT_eq_change_aux {σ : a.S.A.Mor} {y y' : a.S.A.Obj} (h1 : a.S.A.X.src σ = y) (h2 : a.S.A.X.tgt σ = y') {T : ChartTriv a y} {T' : ChartTriv a y'} (hs : y ∈ a.S.A.X.PObj.smoothSet) (hs' : y' ∈ a.S.A.X.PObj.smoothSet)
    {p₀' : T'.i.X.Sp 0} {hp' : p₀' ∈ T'.i.X.O} {Φ₀ : Building.Iso (T.i.X.glued T.i.X.center T.i.X.center_mem) (T'.i.X.glued p₀' hp')} (C : Perturbation.Change T.i.X T'.i.X hp' Φ₀)
    (h : transOf T.i.full T'.i.full (T.ψ y) (T'.ψ y') (ChartTriv.morIso σ h1 h2 T.mem T'.mem) = transOf T.i.full T'.i.full ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ ⟨⟨p₀', hp'⟩⟩ Φ₀) (v : ↥(T.centrePt T.mem hs).T) :
    (show T'.i.X.Sp 0 from (crossT a.S.A.E σ h1 h2 hs hs' (T.centrePt T.mem hs) (T'.centrePt T'.mem hs') v : (T'.centrePt T'.mem hs').c.φ.model.E 0)) =
      scDeriv (E := T.i.X.Sp) (F := T'.i.X.Sp) (C.O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) C.f (T.centrePt T.mem hs).z (show T.i.X.Sp 0 from (v : (T.centrePt T.mem hs).c.φ.model.E 0)) := by
  subst h1 h2
  exact ChartTriv.crossT_eq_change hs hs' C h v

/-- For the unit of `y` the change of the charts is the derivative of the map of the transition: the case of two charts at `y`. -/
private theorem transferT_eq_change_aux {y : a.S.A.Obj} {T : ChartTriv a y} {T' : ChartTriv a y} (hs : y ∈ a.S.A.X.PObj.smoothSet)
    {p₀' : T'.i.X.Sp 0} {hp' : p₀' ∈ T'.i.X.O} {Φ₀ : Building.Iso (T.i.X.glued T.i.X.center T.i.X.center_mem) (T'.i.X.glued p₀' hp')} (C : Perturbation.Change T.i.X T'.i.X hp' Φ₀)
    (h : transOf T.i.full T'.i.full (T.ψ y) (T'.ψ y) (ChartTriv.morIso (T := T) (T' := T') (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) T.mem T'.mem) = transOf T.i.full T'.i.full ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ ⟨⟨p₀', hp'⟩⟩ Φ₀) (v : ↥(T.centrePt T.mem hs).T) :
    (show T'.i.X.Sp 0 from ((T.centrePt T.mem hs).transferT (T'.centrePt T'.mem hs) v).1) =
      scDeriv (E := T.i.X.Sp) (F := T'.i.X.Sp) (C.O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) C.f (T.centrePt T.mem hs).z (show T.i.X.Sp 0 from (v : (T.centrePt T.mem hs).c.φ.model.E 0)) := by
  have h1 := crossT_eq_change_aux (T := T) (T' := T') (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hs hs C h v
  have h2 := crossT_unit_aux a.S.A.E (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hs (T.centrePt T.mem hs) (T'.centrePt T'.mem hs) v
  exact h2.symm.trans h1

/-- The trivialization `T`, near another point of its domain. -/
private def atAux {x y : a.S.A.Obj} (T : ChartTriv a x) (hy : y ∈ T.V) : ChartTriv a y := { T with mem := hy }

private theorem form_atAux {T : ChartTriv a w} (hyT : y ∈ T.V) (z : a.S.A.Obj) : (atAux T hyT).form z = T.form z := by
  delta ChartTriv.form atAux; with_reducible rfl

private theorem morIso_atAux {T : ChartTriv a y} {T' : ChartTriv a w} (hyT : y ∈ T'.V) :
    (show (T.bld y).Iso (T'.bld y) from (ChartTriv.morIso (T := T) (T' := atAux T' hyT) (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) T.mem (atAux T' hyT).mem)) = ChartTriv.morIso (T := T) (T' := T') (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) T.mem hyT := by
  refine ChartTriv.IsMorIso.eq_morIso ?_
  have k := ChartTriv.isMorIso_morIso (T := T) (T' := atAux T' hyT) (h1 := a.S.A.X.src_unit y) (h2 := a.S.A.X.tgt_unit y) (hy := T.mem) (hy' := (atAux T' hyT).mem)
  exact fun w' h h1 h2 => (k w' h h1 h2).trans (DFunLike.congr_fun (form_atAux hyT y) _)

private theorem transferT_atAux {T : ChartTriv a y} {T' : ChartTriv a w} (hyT : y ∈ T'.V) (hs : y ∈ a.S.A.X.PObj.smoothSet) (v : ↥(T.centrePt T.mem hs).T) :
    (show T'.i.X.Sp 0 from ((T.centrePt T.mem hs).transferT (T'.centrePt hyT hs) v).1) = (show T'.i.X.Sp 0 from ((T.centrePt T.mem hs).transferT ((atAux T' hyT).centrePt (atAux T' hyT).mem hs) v).1) := by
  delta ChartTriv.centrePt ChartTriv.chart ChartTriv.localIso ChartTriv.modelChart atAux; with_reducible rfl

/-- **The change of the charts at `y` is the derivative of the map of the transition**, for a chart centred at `y` and a chart near `w`. -/
theorem transferT_eq_change_near {T : ChartTriv a y} {T' : ChartTriv a w} (hyT : y ∈ T'.V) (hs : y ∈ a.S.A.X.PObj.smoothSet)
    {p₀' : T'.i.X.Sp 0} {hp' : p₀' ∈ T'.i.X.O} {Φ₀ : Building.Iso (T.i.X.glued T.i.X.center T.i.X.center_mem) (T'.i.X.glued p₀' hp')} (C : Perturbation.Change T.i.X T'.i.X hp' Φ₀)
    (h : transOf T.i.full T'.i.full (T.ψ y) (T'.ψ y) (ChartTriv.morIso (T := T) (T' := T') (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) T.mem hyT) = transOf T.i.full T'.i.full ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ ⟨⟨p₀', hp'⟩⟩ Φ₀) (v : ↥(T.centrePt T.mem hs).T) :
    (show T'.i.X.Sp 0 from ((T.centrePt T.mem hs).transferT (T'.centrePt hyT hs) v).1) =
      scDeriv (E := T.i.X.Sp) (F := T'.i.X.Sp) (C.O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) C.f (T.centrePt T.mem hs).z (show T.i.X.Sp 0 from (v : (T.centrePt T.mem hs).c.φ.model.E 0)) :=
  (transferT_atAux hyT hs v).trans (transferT_eq_change_aux (T := T) (T' := atAux T' hyT) hs C
    ((congrArg (transOf T.i.full T'.i.full (T.ψ y) (T'.ψ y)) (morIso_atAux hyT)).trans h) v)

namespace CentreSetup

/-! ## 2. The unipotent isomorphism -/

/-- **`P` is the unipotent isomorphism** between the variables of the chart at `y` and the variables of the true derivative: `P (Λ q) = Λ (q + N q)`, where `Λ (q + N q)` are the variables of the vector `q`. -/
def IsCorr (P : CutKer S.c ≃L[ℝ] CutKer S.c) : Prop :=
  ∃ N : S.Src 0 →L[ℝ] S.Src 0, (∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) ∧ ∀ q, P (floorIso S.c S.cut q) = floorIso S.c S.cut (q + N q)

set_option maxHeartbeats 800000 in
/-- **`P` exists and acts trivially on the orientations** of the operator of the floor. -/
theorem exists_isCorr : ∃ P : CutKer S.c ≃L[ℝ] CutKer S.c, S.IsCorr P ∧ ∃ hP : Orientation.Near P (ContinuousLinearEquiv.refl ℝ _) S.flOp S.flOp, ∀ r, glue hP r = r := by
  obtain ⟨N, n1, n2, n3⟩ := S.exists_isVarOf
  obtain ⟨h1, h2⟩ := exists_glue_unip S.op n1 n2
  let P : CutKer S.c ≃L[ℝ] CutKer S.c := (floorIso S.c S.cut).symm.trans ((unip N n1).trans (floorIso S.c S.cut))
  have e : ∀ q, P (floorIso S.c S.cut q) = floorIso S.c S.cut (q + N q) := fun q => congrArg (fun z => floorIso S.c S.cut (z + N z)) ((floorIso S.c S.cut).symm_apply_apply q)
  exact ⟨P, ⟨N, n3, e⟩, exists_glue_transport S.near_floorIso h1 h2 e⟩

variable {X₁ Y₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]

/-- **The orientation at `y` in the reading `R`**: `P ∘ a` and `g` take it to the orientation of the operator of the floor. -/
theorem exists_glue_corr {p : ChartPoint a.S.A.B y} {α : ↥p.T ≃L[ℝ] X₁} {β : ↥p.K ≃L[ℝ] Y₁} {R : FredholmOp X₁ Y₁} {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (hsec : a.S.A.B.HasScPlusSectionsThrough) (hR : Reads p hF.2 α β R)
    {P : CutKer S.c ≃L[ℝ] CutKer S.c} (hP : Orientation.Near P (ContinuousLinearEquiv.refl ℝ _) S.flOp S.flOp) (h1 : ∀ r, glue hP r = r) :
    ∃ h : Orientation.Near ((S.brkA α).trans P) (S.brkG β) R S.flOp, glue h (hR.ofOrx hy hsec (S.or ha hF hsec)) = S.flOr := by
  have k := (S.near_brk (ha := ha) (hF := hF) hsec hR).trans hP
  have h : Orientation.Near ((S.brkA α).trans P) (S.brkG β) R S.flOp := near_congr₂ k (fun _ => rfl) fun _ => rfl
  refine ⟨h, (Orientation.glue_congr h k (fun _ => rfl) (fun _ => rfl) _).trans ?_⟩
  rw [← glue_glue (S.near_brk (ha := ha) (hF := hF) hsec hR) hP k, h1, S.glue_ofOrx hsec hR]

/-! ## 3. The change of the charts -/

variable {T : ChartTriv a w} (hyT : y ∈ T.V)

/-- **`Φ₀` is the identity of `y`**, read in the chart centred at `y` and in the chart `T` near `w`. -/
def IsIdOf (Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)) : Prop :=
  transOf S.T.i.full T.i.full (S.T.ψ y) (T.ψ y) (ChartTriv.morIso (T := S.T) (T' := T) (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) S.T.mem hyT) = transOf S.T.i.full T.i.full ⟨⟨S.T.i.X.center, S.T.i.X.center_mem⟩⟩ ⟨⟨(T.pt y).1, (T.pt y).2⟩⟩ Φ₀

theorem exists_isIdOf : ∃ Φ₀, S.IsIdOf hyT Φ₀ :=
  exists_eq_transOf (b := transOf S.T.i.full T.i.full (S.T.ψ y) (T.ψ y) (ChartTriv.morIso (T := S.T) (T' := T) (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) S.T.mem hyT)) (p := ⟨⟨S.T.i.X.center, S.T.i.X.center_mem⟩⟩) (p' := ⟨⟨(T.pt y).1, (T.pt y).2⟩⟩)
    (ULift.down_injective (Subtype.ext S.centred)) rfl

variable {S hyT} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} (C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀)

/-- A tangent vector at `y` in the chart `T`, as an element of the space on which the maps of the chart are defined. -/
def spOf (T : ChartTriv a w) (hyT : y ∈ T.V) (hy : y ∈ a.S.A.X.PObj.smoothSet) (u : ↥(T.centrePt hyT hy).T) : T.i.X.Sp 0 := u.1

/-- **The derivative of the transition to `T`** is the change of the charts. -/
theorem dtrG_transferT (h : S.IsIdOf hyT Φ₀) (u : ↥(S.T.centrePt S.T.mem hy).T) : S.dtrG C (spOf S.T S.T.mem hy u) = spOf T hyT hy ((S.T.centrePt S.T.mem hy).transferT (T.centrePt hyT hy) u) :=
  (transferT_eq_change_near hyT hy C h u).symm

theorem Dgc_tan (u : ↥(S.T.centrePt S.T.mem hy).T) : S.Dgc (S.M.tan u) = spOf S.T S.T.mem hy u := S.M.Dg_Di u.2

/-- **The derivative of the transition to `T`** in the direction which corresponds to `v` is the vector `α⁻¹ v`. -/
theorem dtrG_tanChange (h : S.IsIdOf hyT Φ₀) (α : ↥(T.centrePt hyT hy).T ≃L[ℝ] X₁) (v : X₁) : S.dtrG C (S.Dgc (Reads.tanChange (p' := S.T.centrePt S.T.mem hy) α S.M.tan v)) = spOf T hyT hy (α.symm v) :=
  (congrArg (S.dtrG C) (Dgc_tan ((T.centrePt hyT hy).transferT (S.T.centrePt S.T.mem hy) (α.symm v)))).trans
    ((dtrG_transferT C h _).trans (congrArg (spOf T hyT hy) (((T.centrePt hyT hy).transferT (S.T.centrePt S.T.mem hy)).symm_apply_apply (α.symm v))))

/-! ## 4. The difference of the levels -/

variable {𝓁 : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1))} (hfl : 𝓁.fl = S.T.i.X.floorLev.fl) (hcyl : 𝓁.cyl = S.T.i.X.floorLev.cyl)
  {P' : Type} [Fintype P'] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)]
  {𝒦 : PointCon 𝓁 (Fin S.T.i.X.N) P' N'} (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u)
  {𝓁u 𝓁v : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1))}

/-- The surfaces are not empty. -/
theorem nonempty_glued (C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀) : Nonempty S.T.i.X.Srf.S ∧ Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S :=
  have i1 : Nonempty S.T.i.X.Srf.S := ⟨(S.T.i.X.A.nonempty 0).choose⟩
  ⟨i1, i1.map C.glIso.φ⟩

set_option maxHeartbeats 800000 in
include hfl hcyl in
/-- **The condition `HasLevelDiff` for `P (a v)`.** Let `y` be an object with one floor and without nodes near a building `w`, for which all gluing parameters `r_l` are different from `0`. For every tangent vector `v` at `y`, read by `α` in the chart near `w`, the element `P (a v)` of the chart centred at `y`
is related to an element of the glued family which satisfies the constraints, with `λ = ds_{j_u}(ṙ) - ds_{j_v}(ṙ)`, where `ṙ` are the components of `α⁻¹ v` in the directions of the gluing parameters and `s_j` is the shift of the floor `j`. -/
theorem hasLevelDiff_brk [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S] (h : S.IsIdOf hyT Φ₀) (hr : ∀ l, (T.pt y).1.1.1 l ≠ 0) (hP : ∀ p, 𝒦.pt p ∉ S.T.i.X.B.special) (ht : 𝒦.IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u)
    (h1 : ∀ p p', 𝒦.pt p ∈ 𝓁.cyl → 𝒦.pt p' ∈ connectedComponent (𝒦.pt p) → p' = p) (hK : S.ConFrom C 𝒦) (hu : 𝓁u.fl = 𝓁.fl) (hv : 𝓁v.fl = 𝓁.fl) (cu : 𝓁u.cyl = 𝓁.cyl) (cv : 𝓁v.cyl = 𝓁.cyl)
    {i : Fin (S.T.i.X.B.top + 1)} {ju jv : Fin (T.i.X.B.top + 1)} (hAu : S.AnchorsFrom C 𝓁u i ju) (hAv : S.AnchorsFrom C 𝓁v i jv) {P : CutKer S.c ≃L[ℝ] CutKer S.c} (hc : S.IsCorr P) (α : ↥(T.centrePt hyT hy).T ≃L[ℝ] X₁) (v : X₁) :
    S.HasLevelDiff C.glVar 𝒦 D₀' 𝓁u 𝓁v i (P (S.brkA α v)) (T.i.X.shDer (T.pt y).1.1.1 ju (spOf T hyT hy (α.symm v)).1.1 - T.i.X.shDer (T.pt y).1.1.1 jv (spOf T hyT hy (α.symm v)).1.1) := by
  obtain ⟨N, n1, n2⟩ := hc
  rw [← dtrG_tanChange C h α v, S.brkA_apply, n2]
  exact S.hasLevelDiff_glued C hfl hcyl D₀' hr hP ht h1 hK hu hv cu cv hAu hAv n1 _ (incl_split S.c S.𝒪.hasOrbitEnds S.cut _)

include hfl hcyl in
/-- **The case of one interface**: if `𝓁_u` has the anchors of the floor above the interface `l` and `𝓁_v` those of the floor below it, then `λ = φ'(r_l) ṙ_l`, with the gluing profile `φ(r) = e^{1/r} - e`. The number `φ'(r_l)` is negative. -/
theorem hasLevelDiff_iface [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S] (h : S.IsIdOf hyT Φ₀) (hr : ∀ l, (T.pt y).1.1.1 l ≠ 0) (hP : ∀ p, 𝒦.pt p ∉ S.T.i.X.B.special) (ht : 𝒦.IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u)
    (h1 : ∀ p p', 𝒦.pt p ∈ 𝓁.cyl → 𝒦.pt p' ∈ connectedComponent (𝒦.pt p) → p' = p) (hK : S.ConFrom C 𝒦) (hu : 𝓁u.fl = 𝓁.fl) (hv : 𝓁v.fl = 𝓁.fl) (cu : 𝓁u.cyl = 𝓁.cyl) (cv : 𝓁v.cyl = 𝓁.cyl)
    {i : Fin (S.T.i.X.B.top + 1)} {l : Fin T.i.X.B.top} (hAu : S.AnchorsFrom C 𝓁u i l.succ) (hAv : S.AnchorsFrom C 𝓁v i l.castSucc) {P : CutKer S.c ≃L[ℝ] CutKer S.c} (hc : S.IsCorr P) (α : ↥(T.centrePt hyT hy).T ≃L[ℝ] X₁) (v : X₁) :
    S.HasLevelDiff C.glVar 𝒦 D₀' 𝓁u 𝓁v i (P (S.brkA α v)) (deriv expProfile ((T.pt y).1.1.1 l) * (spOf T hyT hy (α.symm v)).1.1 l) := by
  rw [← T.i.X.shDer_succ hr l]
  exact hasLevelDiff_brk C hfl hcyl D₀' h hr hP ht h1 hK hu hv cu cv hAu hAv hc α v

end CentreSetup

/-- The derivative of the gluing profile is negative. -/
theorem deriv_expProfile_neg {r : ℝ} (hr : r ≠ 0) : deriv expProfile r < 0 := by
  have h : HasDerivAt expProfile (Real.exp r⁻¹ * (-(r ^ 2)⁻¹)) r := ((Real.hasDerivAt_exp _).comp r (hasDerivAt_inv hr)).sub_const _
  rw [h.deriv]
  have : 0 < (r ^ 2)⁻¹ := inv_pos.2 (by positivity)
  nlinarith [Real.exp_pos r⁻¹, mul_pos (Real.exp_pos r⁻¹) this]

end All

end SFT
