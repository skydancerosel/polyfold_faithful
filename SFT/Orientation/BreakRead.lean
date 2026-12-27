import SFT.Orientation.FacePoint
import SFT.Orientation.CentreOr

/-!
# The orientation at a point near a building with several floors, read in the filled section

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 6.2.1 and 6.6.2.

`X` is a chart centred at a building `w` with two floors, `y` a smooth object near `w` whose building `α'` has one floor and no nodes. There are two operators at `y`: the restriction `d.resOp` of the linearized filled section of the chart `X`, and the operator of the floor of `α'` in a chart centred at `y`, on `{e = 0, ℓ = 0}`. The orientation `o (y, d)` is defined by
the second one.

* **`tanChange_eq_scDeriv`**: the isomorphism `a` of the domains of the two operators is the derivative of the transition map between the two charts, in the coordinates of both.
* **`fibreChange_eq_transition`**, `CentreSetup.brkG_apply`: the isomorphism `g` of the targets is the fibre map of the bundle transition, in the coordinates of both.
* **`CentreSetup.glue_ofOrx`**: the reading of `o (y, d)` in any other reading of `Lin (∂̄_J̃, y)`, in particular in `d.resOp` (`ChartTriv.reads_face`), is taken by `a` and the map `g` of the fibres to the orientation `floorSurfOr` of the operator of the floor. No sign appears.

Nothing is assumed on the index of `α'` or on the number of its components.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation

/-! ## 1. The isomorphism of the domains is the derivative of the transition map -/

section Abstract

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {x : X} {p p' : ChartPoint B x} {G F' G₂ F₂ : ScBanach} {C : Set (G 0)} {C₂ : Set (G₂ 0)}

/-- The transition map from the parametrization `M` by a retract to the parametrization `M'` by a quadrant: `u ↦ (g')⁻¹ (φ' (φ⁻¹ (g (r u))))`. -/
def transMap (M : RetractParam p G F' C) (M' : ChartParam p' G₂ F₂ C₂) (u : G 0) : G₂ 0 := M'.inv (p.c.φ.transition p'.c.φ (M.gr u))

/-- **The isomorphism of the domains of two readings is the derivative of the transition map** at the centre, on the tangent space of the retract. The transition map is defined near the centre: on a relatively open set `W₀` it has values in the domain of `M'`, and it takes the centre of `M` to that of `M'`. -/
theorem tanChange_eq_scDeriv (M : RetractParam p G F' C) (M' : ChartParam p' G₂ F₂ C₂) :
    ∃ W₀ ⊆ M.U, IsRelOpenInQuadrant G C W₀ ∧ G.toBase 1 M.cen ∈ W₀ ∧ (∀ u ∈ W₀, M.gr u ∈ p.c.φ.overlap p'.c.φ ∧ transMap M M' u ∈ M'.W ∧ M'.g (transMap M M' u) = p.c.φ.transition p'.c.φ (M.gr u)) ∧
      transMap M M' (G.toBase 1 M.cen) = G₂.toBase 1 M'.cen ∧ IsSc1 (E := G) (F := G₂) W₀ (transMap M M') ∧ ∀ v, Reads.tanChange (p := p) (p' := p') M.tan M'.tan v = scDeriv (E := G) (F := G₂) W₀ (transMap M M') M.cen v := by
  -- the domain of the transition of the charts
  have k1 : IsRelOpenInQuadrant G C (M.U ∩ M.gr ⁻¹' p.overlapW p') := M.relOpen.inter_preimage (M.smooth_gr.isSc1.isSc0.continuousOn_base) (p.isOpen_overlapW p')
  have k2 : ∀ u ∈ M.U ∩ M.gr ⁻¹' p.overlapW p', M.gr u ∈ p.c.φ.overlap p'.c.φ := fun u hu => by rw [p.overlap_eq p']; exact ⟨M.maps_gr hu.1, hu.2⟩
  have k3 : MapsTo M.gr (M.U ∩ M.gr ⁻¹' p.overlapW p') (p.baseRet p').U := fun u hu => (p.baseRet p').retract_subset (by rw [p.baseRet_retract]; exact k2 u hu)
  have k4 : IsSc1 (E := G) (F := p.c.φ.model.E) (M.U ∩ M.gr ⁻¹' p.overlapW p') M.gr := (M.smooth_gr.of_subset k1.isScDomain inter_subset_left).isSc1
  have k5 : ∀ u ∈ M.U ∩ M.gr ⁻¹' p.overlapW p', p.baseRet p' (M.gr u) = M.gr u := fun u hu => M.r_gr hu.1
  have hcen : G.toBase 1 M.cen ∈ M.U ∩ M.gr ⁻¹' p.overlapW p' := ⟨M.cen_memU, by
    have h1 := p.toBase_z_mem_overlap p'
    rw [p.overlap_eq p', p.toBase_z, ← M.gr_cen] at h1; exact h1.2⟩
  have k6 : IsSc1 (E := G) (F := p'.c.φ.model.E) (M.U ∩ M.gr ⁻¹' p.overlapW p') ((p.c.φ.transition p'.c.φ ∘ p.baseRet p') ∘ M.gr) := (theorem_1_3_1' k1.isScDomain (p.baseRet p').isScDomain k4 (p.isSc1_transition p') k3).1
  have k7 : ∀ u ∈ M.U ∩ M.gr ⁻¹' p.overlapW p', ((p.c.φ.transition p'.c.φ ∘ p.baseRet p') ∘ M.gr) u = p.c.φ.transition p'.c.φ (M.gr u) := fun u hu => congrArg (p.c.φ.transition p'.c.φ) (k5 u hu)
  have k8 : ∀ u ∈ M.U ∩ M.gr ⁻¹' p.overlapW p', p.c.φ.transition p'.c.φ (M.gr u) ∈ p'.c.φ.model.O := fun u hu => p'.c.φ.overlap_subset p.c.φ (p.c.φ.transition_mapsTo p'.c.φ (k2 u hu))
  -- the domain of the transition map
  have r1 : IsRelOpenInQuadrant G C ((M.U ∩ M.gr ⁻¹' p.overlapW p') ∩ ((p.c.φ.transition p'.c.φ ∘ p.baseRet p') ∘ M.gr) ⁻¹' M'.N) := k1.inter_preimage k6.isSc0.continuousOn_base M'.isOpen_N
  set W₀ := (M.U ∩ M.gr ⁻¹' p.overlapW p') ∩ ((p.c.φ.transition p'.c.φ ∘ p.baseRet p') ∘ M.gr) ⁻¹' M'.N with hW₀
  have r2 : ∀ u ∈ W₀, p.c.φ.transition p'.c.φ (M.gr u) ∈ p'.c.φ.model.O ∩ M'.N := fun u hu => ⟨k8 u hu.1, by rw [← k7 u hu.1]; exact hu.2⟩
  have hc0 : p.c.φ.transition p'.c.φ (M.gr (G.toBase 1 M.cen)) = p'.c.φ x := by rw [M.gr_cen, p.c.φ.transition_apply p'.c.φ p.mem_source]
  have hcW : G.toBase 1 M.cen ∈ W₀ := ⟨hcen, by
    change ((p.c.φ.transition p'.c.φ ∘ p.baseRet p') ∘ M.gr) (G.toBase 1 M.cen) ∈ M'.N
    rw [k7 _ hcen, hc0, ← M'.g_cen]; exact M'.g_mem_N _ M'.cen_mem⟩
  have hr' : ∀ u ∈ W₀, r p'.c.R (p.c.φ.transition p'.c.φ (M.gr u)) = p.c.φ.transition p'.c.φ (M.gr u) := fun u hu => r_eq_self p'.c.isRetraction (p'.c.r_image ▸ (r2 u hu).1)
  have r3 : MapsTo ((p.c.φ.transition p'.c.φ ∘ p.baseRet p') ∘ M.gr) W₀ (p'.c.U ∩ r p'.c.R ⁻¹' M'.N) := fun u hu => by
    rw [k7 u hu.1]
    refine ⟨mem_U_of_mem_O p'.c.isRetraction (p'.c.r_image ▸ (r2 u hu).1), ?_⟩
    change r p'.c.R _ ∈ M'.N
    rw [hr' u hu]; exact (r2 u hu).2
  have k6' : IsSc1 (E := G) (F := p'.c.φ.model.E) W₀ ((p.c.φ.transition p'.c.φ ∘ p.baseRet p') ∘ M.gr) := k6.of_subset inter_subset_left
  have r4 : IsSc1 (E := G) (F := G₂) W₀ ((M'.inv ∘ r p'.c.R) ∘ ((p.c.φ.transition p'.c.φ ∘ p.baseRet p') ∘ M.gr)) := (theorem_1_3_1' r1.isScDomain M'.relOpen_N.isScDomain k6' M'.smooth_inv.isSc1 r3).1
  have r5 : EqOn ((M'.inv ∘ r p'.c.R) ∘ ((p.c.φ.transition p'.c.φ ∘ p.baseRet p') ∘ M.gr)) (transMap M M') W₀ := fun u hu => by
    change M'.inv (r p'.c.R (((p.c.φ.transition p'.c.φ ∘ p.baseRet p') ∘ M.gr) u)) = _
    rw [k7 u hu.1, hr' u hu]; rfl
  have r6 : IsSc1 (E := G) (F := G₂) W₀ (transMap M M') := r4.congr r5
  refine ⟨W₀, fun u hu => hu.1.1, r1, hcW, fun u hu => ⟨k2 u hu.1, M'.g_inv _ (r2 u hu)⟩, ?_, r6, fun v => ?_⟩
  · change M'.inv _ = _
    rw [hc0, ← M'.g_cen, M'.inv_g _ M'.cen_mem]
  · -- the chain rule
    have hz : M.cen ∈ G.lvlSet W₀ 1 := hcW
    have h1 := scDeriv_comp_apply' (G := p'.c.φ.model.E) r1 (p.baseRet p').relOpen (k4.of_subset inter_subset_left) (p.isSc1_transition p') (fun u hu => k3 hu.1) hz v
    rw [M.levelMap_gr] at h1
    have h2 := scDeriv_comp_apply' (G := G₂) r1 M'.relOpen_N k6' M'.smooth_inv.isSc1 r3 hz v
    have h3 : levelMap (E := G) (F := p'.c.φ.model.E) ((p.c.φ.transition p'.c.φ ∘ p.baseRet p') ∘ M.gr) 1 M.cen = p'.z := levelMap_eq_of_toBase_eq (by rw [k7 _ hcen, hc0]; exact p'.toBase_z)
    have h4 : scDeriv (E := G) (F := p.c.φ.model.E) W₀ M.gr M.cen = M.Dg := scDeriv_eq_of_eqOn_relOpen r1 (k4.of_subset inter_subset_left) M.smooth_gr.isSc1 subset_rfl (fun u hu => hu.1.1) (fun _ _ => rfl) hz
    rw [h3, ← h1, h4] at h2
    change M'.Di (p.baseDeriv p' (M.Dg v)) = _
    refine h2.trans ?_
    exact congrArg (fun T : G 0 →L[ℝ] G₂ 0 => T v) (scDeriv_eq_of_eqOn_relOpen r1 r4 r6 subset_rfl subset_rfl r5 hz)

/-- **The isomorphism of the targets of two readings is the fibre map of the bundle transition** at the point, in the coordinates of both: `η ↦ A' ((Φ' ∘ Φ⁻¹) (φ(x), B η)).2`. -/
theorem fibreChange_eq_transition (M : RetractParam p G F' C) (M' : ChartParam p' G₂ F₂ C₂) (η : rangeS M.dq) :
    Reads.fibreChange (p := p) (p' := p') M.fibre M'.fibre η = M'.A (G₂.toBase 1 M'.cen) (p.c.transition p'.c (p.c.φ x, M.Bc η)).2 := by
  have h1 := p.fiberMap_apply_of_mem p' (M.Bc_mem _ (M.dq_eq_of_mem η.2))
  rw [p.toBase_z] at h1
  exact congrArg (M'.A (G₂.toBase 1 M'.cen)) h1

/-- The same for any reading: `Γ' = A' ∘ (Φ' ∘ Φ⁻¹) (φ(x), ·) ∘ β⁻¹`. -/
theorem fibreChange_eq_transition' {Y₁ : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] (β : ↥p.K ≃L[ℝ] Y₁) (M' : ChartParam p' G₂ F₂ C₂) (η : Y₁) :
    Reads.fibreChange (p := p) (p' := p') β M'.fibre η = M'.A (G₂.toBase 1 M'.cen) (p.c.transition p'.c (p.c.φ x, (β.symm η : p.c.F 0))).2 := by
  have h1 := p.fiberMap_apply_of_mem p' (β.symm η).2
  rw [p.toBase_z] at h1
  exact congrArg (M'.A (G₂.toBase 1 M'.cen)) h1

/-- The same with the change of the fibres in the target given as `T`. -/
theorem fibreChange_eq_of_A {Y₁ : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] (β : ↥p.K ≃L[ℝ] Y₁) (M' : ChartParam p' G₂ F₂ C₂) {T : p'.c.F 0 → F₂ 0} (hT : ∀ k, M'.A (G₂.toBase 1 M'.cen) k = T k) (η : Y₁) :
    Reads.fibreChange (p := p) (p' := p') β (M'.fibre.trans (ContinuousLinearEquiv.refl ℝ (F₂ 0))) η = T (p.c.transition p'.c (p.c.φ x, (β.symm η : p.c.F 0))).2 :=
  (fibreChange_eq_transition' β M' η).trans (hT _)

/-- A reading followed by an isomorphism of Fredholm operators up to compact operators. -/
theorem Reads.after {f : X → Y} {hf : B.IsScFredholmSection f} {X₁ Y₁ X₂ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    {α : ↥p.T ≃L[ℝ] X₁} {β : ↥p.K ≃L[ℝ] Y₁} {T : FredholmOp X₁ Y₁} {S : FredholmOp X₂ Y₂} {A : X₁ ≃L[ℝ] X₂} {Γ : Y₁ ≃L[ℝ] Y₂} (h : Reads p hf α β T) (n : Orientation.Near A Γ T S) : Reads p hf (α.trans A) (β.trans Γ) S := fun L hL => (h L hL).trans n

/-- Both readings give the same orientation. -/
theorem Reads.toOrx_after {f : X → Y} {hf : B.IsScFredholmSection f} {X₁ Y₁ X₂ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    {α : ↥p.T ≃L[ℝ] X₁} {β : ↥p.K ≃L[ℝ] Y₁} {T : FredholmOp X₁ Y₁} {S : FredholmOp X₂ Y₂} {A : X₁ ≃L[ℝ] X₂} {Γ : Y₁ ≃L[ℝ] Y₂} (h : Reads p hf α β T) (n : Orientation.Near A Γ T S) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) (o : Orientation.Or T) :
    (h.after n).toOrx hx hs (glue n o) = h.toOrx hx hs o := by
  obtain ⟨L, hL⟩ := p.linSet_nonempty hf hx hs
  obtain ⟨r, hr⟩ := (p.orTransfer (chartPtOf (orChart B x) (isChart_orChart x) (mem_orChart x) hx) hf hx).surjective (h.toOrx hx hs o)
  have h1 := (h.toOrx_eq_iff hx hs o r hL).1 hr.symm
  rw [← hr]
  refine ((h.after n).toOrx_eq_iff hx hs (glue n o) r hL).2 ?_
  rw [← h1]
  exact (glue_glue (h L hL) n _ _).symm

end Abstract

/-! ## 2. The orientation at `y` -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy)

/-- The operator of the floor on `{e = 0, ℓ = 0}`. -/
def flOp : FredholmOp (CutKer S.c) (((mapBundle S.𝒜 S.h).sp 2 (le_refl 2)) 0) := floorOp S.c S.𝒪.hasOrbitEnds

/-- The orientation of the operator of the floor. -/
def flOr : Or S.flOp := floorSurfOr S.𝒜 S.h S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked (S.T.i.X.pointCon_isTransversal S.𝒜 S.h) S.c (oneFloorOr S.T.i.X.B.top) S.uses S.nodup S.all

/-- `Λ` takes the operator in the variables of the chart to the operator of the floor. -/
theorem near_floorIso : Orientation.Near (floorIso S.c S.cut) (ContinuousLinearEquiv.refl ℝ _) S.op S.flOp := near_of_eq fun _ => rfl

/-- It takes the orientation in the variables of the chart to `flOr`. -/
theorem glue_floorIso : glue S.near_floorIso S.opOr = S.flOr :=
  (glue_eq_conjOr S.near_floorIso (fun _ => rfl) _).trans ((conjOr_conjOr_congr (A'' := ContinuousLinearEquiv.refl ℝ _) (Γ'' := ContinuousLinearEquiv.refl ℝ _) _ _ (fun _ => rfl) (fun v => (floorIso S.c S.cut).apply_symm_apply v) (fun _ => rfl) S.flOr).trans (conjOr_refl _ _))

/-- The operator of the floor is a reading of `Lin (∂̄_J̃, y)`. -/
theorem reads_flOp (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) : Reads (S.T.centrePt S.T.mem hy) hF.2 (S.M.tan.trans (floorIso S.c S.cut)) (S.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _)) S.flOp :=
  (S.M.reads hF.2 (S.isCompactOperator_op ha hF)).after S.near_floorIso

/-- **The orientation of `DET (∂̄_J̃, y)` in the reading by the operator of the floor** is `flOr`. -/
theorem toOrx_flOr (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) : (S.reads_flOp ha hF).toOrx hy hsec S.flOr = S.or ha hF hsec := by
  rw [← S.glue_floorIso]
  exact (Reads.toOrx_after (S.M.reads hF.2 (S.isCompactOperator_op ha hF)) S.near_floorIso hy hsec S.opOr).trans (S.M.reads_toOrx hF.2 (S.isCompactOperator_op ha hF) hy hsec S.opOr)

variable {X₁ Y₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  {p : ChartPoint a.S.A.B y} {α : ↥p.T ≃L[ℝ] X₁} {β : ↥p.K ≃L[ℝ] Y₁} {R : FredholmOp X₁ Y₁}

/-- The isomorphism `a` of the domain of a reading `R` with `{e = 0, ℓ = 0}`: the derivative of the transition map to the chart centred at `y`, followed by `Λ`. -/
def brkA (α : ↥p.T ≃L[ℝ] X₁) : X₁ ≃L[ℝ] CutKer S.c := Reads.tanChange (p := p) (p' := S.T.centrePt S.T.mem hy) α (S.M.tan.trans (floorIso S.c S.cut))

/-- The isomorphism `g` of the target of a reading `R` with the forms along the map of the floor. -/
def brkG (β : ↥p.K ≃L[ℝ] Y₁) : Y₁ ≃L[ℝ] ((mapBundle S.𝒜 S.h).sp 2 (le_refl 2)) 0 := Reads.fibreChange (p := p) (p' := S.T.centrePt S.T.mem hy) β (S.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _))

theorem brkA_apply (v : X₁) : S.brkA α v = floorIso S.c S.cut (Reads.tanChange (p := p) (p' := S.T.centrePt S.T.mem hy) α S.M.tan v) := rfl

/-- **The formula for `g`**: `g η = A ((Φ' ∘ Φ⁻¹) (φ(y), β⁻¹ η)).2`, where `Φ' ∘ Φ⁻¹` is the transition map of the bundle charts at `y` and `A` the change of the fibres in the chart centred at `y`. -/
theorem brkG_apply (β : ↥p.K ≃L[ℝ] Y₁) (η : Y₁) : S.brkG β η = S.Fc.A (S.T.pt y).1 (p.c.transition (S.T.centrePt S.T.mem hy).c (p.c.φ y, (β.symm η : p.c.F 0))).2 := by
  have h1 : S.C.fwd (inclK ((KSrc S.T.i.X S.𝒜 S.h).toBase 1 S.M.cen)) = (S.T.pt y).1 := (congrFun S.M_g _).symm.trans S.M.g_cen
  have h2 : S.M.A ((KSrc S.T.i.X S.𝒜 S.h).toBase 1 S.M.cen) = S.Fc.A (S.T.pt y).1 := (congrFun S.M_A _).trans (congrArg S.Fc.A h1)
  exact fibreChange_eq_of_A β S.M (fun k => congrArg (fun T => T k) h2) η

/-- `R` and the operator of the floor correspond to each other up to a compact operator. -/
theorem near_brk {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (hsec : a.S.A.B.HasScPlusSectionsThrough) (hR : Reads p hF.2 α β R) : Orientation.Near (S.brkA α) (S.brkG β) R S.flOp :=
  hR.near_change (S.reads_flOp ha hF) hy hsec

/-- **The orientation at `y` in any reading** `R` of `Lin (∂̄_J̃, y)`, in particular in the linearized filled section of a chart centred at a building near `y`: `a` and `g` take the reading of the orientation of `DET (∂̄_J̃, y)` to the orientation of the operator of the floor. -/
theorem glue_ofOrx {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (hsec : a.S.A.B.HasScPlusSectionsThrough) (hR : Reads p hF.2 α β R) : glue (S.near_brk (ha := ha) (hF := hF) hsec hR) (hR.ofOrx hy hsec (S.or ha hF hsec)) = S.flOr :=
  (hR.toOrx_eq_toOrx_iff (S.reads_flOp ha hF) hy hsec _ _).1 ((hR.toOrx_ofOrx hy hsec _).trans (S.toOrx_flOr ha hF hsec).symm)

/-- The same for the relation `IsCentreOr`: for every orientation `o` at `y` given by the decoration `d` there are choices in a chart centred at `y`, with the decoration `d`, for which `a` and `g` take the reading of `o` to the orientation of the operator of the floor. -/
theorem _root_.SFT.IsCentreOr.exists_glue {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough} {d : ModelDeco a bp y} {o : Orx a.F hF.2 y hy} (ho : IsCentreOr ha hF hsec 𝔉 hy d o) (hR : Reads p hF.2 α β R) :
    ∃ S : CentreSetup a 𝔉 bp hy, S.deco = d ∧ glue (S.near_brk (ha := ha) (hF := hF) hsec hR) (hR.ofOrx hy hsec o) = S.flOr := by
  obtain ⟨S, h1, rfl⟩ := ho
  exact ⟨S, h1, S.glue_ofOrx hsec hR⟩

end CentreSetup

end SFT
