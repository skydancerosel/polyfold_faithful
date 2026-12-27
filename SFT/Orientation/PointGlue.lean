import SFT.Orientation.PointVelocity
import SFT.Orientation.PointChoice
import SFT.Orientation.CentreGlue

/-!
# The orientation of a chart and the orientation at a point of another chart

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4 and §18.3.

`Φ₀` is an isomorphism of the building at the centre of a chart `X` with the building at a point `p₀'` of a chart `X'`; `e : (S, j) → (S', j'(v₀'))` is the isomorphism of the surfaces (`ChartData.isoPt`). For `X` there is the orientation `chartOr` of the operator at the centre,
for `X'` the orientation `PtChoice.or` at `p₀'`.

* `ChartData.holFields_point`, `PtChoice.splitsOff`: with the structure `j'(v₀')` the surface has no holomorphic vector fields with zeros at the marked points, and the variations split off the trivial cylinders.
* `Change.related_of_curve_pt`: the derivative of a transition in the variables of the two floors.
* `ChartData.ends_point`: the decorations.
* **`ChartData.chartOr_point`**: an isomorphism `Q` of the variables which describes the same variations takes the first orientation to the second.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

/-! ## 1. General facts -/

section Abstract

variable {E₀ F₀ F₁ C₀ C₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup C₀] [NormedSpace ℝ C₀] [CompleteSpace C₀] [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [CompleteSpace C₁]

/-- `Moves.through` with a change of the variables on the left side only. -/
theorem Moves.through_left {T : FredholmOp C₀ F₀} {T' : FredholmOp C₁ F₁} {M : C₀ ≃L[ℝ] C₁} {o : Or T} {o' : Or T'} {R : F₀ → F₁ → Prop} (hm : Moves M o o' R) {L : E₀ ≃L[ℝ] C₀} {A : E₀ ≃L[ℝ] C₁} {N : E₀ →L[ℝ] E₀} (n1 : ∀ q, N (N q) = 0) (n2 : IsCompactOperator N)
    (hA : ∀ q, M (L (unip N n1 q)) = A q) : Moves A (conjOr L.symm (ContinuousLinearEquiv.refl ℝ F₀) (conjOp_spec _ _ _) o) o' R := by
  obtain ⟨Γ, hN, hv, hG⟩ := hm
  obtain ⟨hP, hP1⟩ := exists_glue_unip (conjOp L.symm (ContinuousLinearEquiv.refl ℝ F₀) T) n1 n2
  have h0 : Orientation.Near L.symm (ContinuousLinearEquiv.refl ℝ F₀) T (conjOp L.symm (ContinuousLinearEquiv.refl ℝ F₀) T) := near_of_eq (conjOp_spec _ _ _)
  have k1 := h0.symm.trans hN
  have k2 := hP.trans k1
  have h : Orientation.Near A Γ (conjOp L.symm (ContinuousLinearEquiv.refl ℝ F₀) T) T' := near_congr₂ k2 hA fun _ => rfl
  refine ⟨Γ, h, hv, ?_⟩
  have a1 : ∀ r, glue h r = glue k2 r := fun r => Orientation.glue_congr _ _ (fun q => (hA q).symm) (fun _ => rfl) r
  have a2 : glue h0.symm (glue h0 o) = o := by
    rw [glue_glue h0 h0.symm (h0.trans h0.symm)]
    exact (Orientation.glue_congr _ (near_of_eq fun _ => rfl) (fun q => L.apply_symm_apply q) (fun _ => rfl) o).trans (glue_refl _ o)
  rw [← glue_eq_conjOr h0 (conjOp_spec _ _ _), a1, ← glue_glue hP k1 k2, hP1, ← glue_glue h0.symm hN k1, a2, hG]

/-- A function which does not depend on `e` has the derivative `0` in the direction `e`. -/
theorem fderiv_eq_zero_of_const {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F} {v e : V} (hf : DifferentiableAt ℝ f v) (h : ∀ t : ℝ, f (v + t • e) = f v) : fderiv ℝ f v e = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => v + t • e) e 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
  have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by rw [zero_smul, add_zero])
  have h3 : (f ∘ fun t : ℝ => v + t • e) = fun _ => f v := funext h
  rw [h3] at h2
  exact h2.unique (hasDerivAt_const (0 : ℝ) (f v))

end Abstract

/-- **The dimension of the holomorphic vector fields does not depend on the complex structure**, if the variations are parametrized by the same space. -/
theorem holFields_eq_bot_of_domainVar {m : ℕ} {N : NodalSurface m} {k : AlmostComplexStructure E2 N.S} {Z : Set N.S} (hZ : Z.Finite) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (𝒱 : DomainVar N.j Z V) (𝒱' : DomainVar k Z V) (h : holFields N.j Z = ⊥) : holFields k Z = ⊥ := by
  have key : ∀ {k : AlmostComplexStructure E2 N.S} (𝒱 : DomainVar k Z V), finrank ℝ V = finrank ℝ (General.H1 k Z) := fun {k} 𝒱 => by
    let f : V →ₗ[ℝ] General.H1 k Z := ((imDbar k Z).mkQ.restrictScalars ℝ) ∘ₗ 𝒱.A
    exact (LinearEquiv.ofBijective f 𝒱.bij).finrank_eq
  obtain ⟨-, -, h1⟩ := finrank_H1_sub_holFields (X := N) hZ
  obtain ⟨-, h2, h3⟩ := finrank_H1_sub_holFields (X := GWMemoir.General.withJ N k) hZ
  have h4 := h3.trans h1.symm
  have h5 : (finrank ℝ (General.H1 k Z) : ℤ) - finrank ℝ (holFields k Z) = finrank ℝ (General.H1 N.j Z) - finrank ℝ (holFields N.j Z) := h4
  rw [← key 𝒱, ← key 𝒱', h, finrank_bot] at h5
  have h6 : finrank ℝ (holFields k Z) = 0 := by omega
  haveI : FiniteDimensional ℝ (holFields k Z) := h2
  exact Submodule.finrank_eq_zero.1 h6

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace ChartData

variable {X X' : ChartData δ}

/-- **The change of the embedding on the fibres of the bundle**, along an isomorphism to an arbitrary surface. -/
theorem cvT_tanG_pt (𝒜 : Ambient J (emC X.L)) (𝒜' : Ambient J (emC X'.L)) {Y : NodedSurface} (e : X.Srf.Iso Y) {u' : Y.S → Q} {Θ : RN X.N → RN X'.N} (hs : ContDiff ℝ ∞ Θ) (he : ∀ q, Θ (X.L.emb q) = X'.L.emb q) {y : X.Srf.S} (hu : X.B.u y = u' (e.φ y))
    {w : ℝ × (Fin X.N → ℝ)} (hw : 𝒜.aP (emC X.L (X.B.u y)) w = w) (r : ℝ) :
    (((cvT X.N w).1 + r, fderiv ℝ Θ (X.L.emb (X.B.u y)) (cvT X.N w).2) : ℝ × RN X'.N) = cvT X'.N (tanG e 𝒜 𝒜' u' y (w + (r, 0))) := by
  obtain ⟨v, hv⟩ := exists_aP 𝒜 (X.B.u y) w
  rw [hw] at hv
  obtain ⟨s, x⟩ := w
  obtain rfl : x = tanMap E (emC X.L) (X.B.u y) v := congrArg Prod.snd hv
  have h1 : ((s, tanMap E (emC X.L) (X.B.u y) v) + (r, 0) : ℝ × (Fin X.N → ℝ)) = (s + r, tanMap E (emC X.L) (X.B.u y) v) := Prod.ext rfl (add_zero _)
  rw [h1, hu, tanG_apply', cvT_apply, cvT_apply, fderiv_tanMap hs he]

/-! ## 2. The surface at the point -/

/-- **With the structure `j(v)` there are no holomorphic vector fields with zeros at the marked points**, if the derivatives of `j` at `v` are the variations of the domain. -/
theorem holFields_point (X : ChartData δ) {k : AlmostComplexStructure E2 X.Srf.S} (𝒱 : DomainVar k {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar) : holFields k {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} = ⊥ := by
  haveI : Nonempty X.Srf.S := ⟨(X.A.nonempty 0).choose⟩
  have hZ : {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}.Finite := by
    rw [show {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} = X.B.special ∪ X.P from Set.ext fun _ => mem_marked_iff]
    exact X.finite_marked
  exact holFields_eq_bot_of_domainVar (N := X.Srf.conn) hZ X.𝓕.domainVar 𝒱 X.holFields_marked'

namespace PtChoice

variable {p : X.Sp 0} {hp : p ∈ X.O} {𝒜 : Ambient J (emC X.L)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {ray : X.Srf.S → E2} {l : List (endSystem δ X.hB).Γ} (d : PtChoice hp 𝒜 𝔉 ray l)

open Classical in
/-- **The variations at `p` split off the trivial cylinders**, if the building has one floor. -/
theorem splitsOff (hT : X.B.top = 0) : d.𝒱.SplitsOff (X.floorLevAt p.2).cyl := fun v => by
  let v' : X.VS := fun c => if ∃ y : (X.Y c).S, X.B.IsTrivialCyl (⟨c, y⟩ : X.Srf.S) then 0 else v c
  have hd : ∀ x : X.Srf.S, DifferentiableAt ℝ (fun w : X.VS => (X.strJ w).J x) p.2 := fun x => (SmoothFamilyAt.contDiffAt d.smooth x).differentiableAt (by simp)
  have h0 : ∀ (x : X.Srf.S) (w : X.VS), w x.1 = 0 → (d.𝒱.A w).val x = 0 := fun x w hw => by
    rw [d.var, KSfield_apply]
    refine fderiv_eq_zero_of_const (hd x) fun t => ?_
    have h1 : (p.2 + t • w : X.VS) x.1 = p.2 x.1 := by
      change p.2 x.1 + t • w x.1 = p.2 x.1
      rw [hw, smul_zero, add_zero]
    change ((X.𝓕.S.G x.1).𝔡.j ((p.2 + t • w : X.VS) x.1)).J x.2 = ((X.𝓕.S.G x.1).𝔡.j (p.2 x.1)).J x.2
    rw [h1]
  refine ⟨v', fun y hy => h0 y v' (if_pos ⟨y.2, hy⟩), fun y hy => ?_⟩
  have h2 := h0 y (v' - v) (by
    change v' y.1 - v y.1 = 0
    rw [show v' y.1 = v y.1 from if_neg fun ⟨z, hz⟩ => hy (X.cyl_piece hT hz), sub_self])
  rw [map_sub] at h2
  exact sub_eq_zero.1 h2

variable [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)]

/-- The variables of an element of the space on which the operator of the floor is defined. -/
theorem incl_split (x : d.Dm) : d.c.incl ((floorSplit 𝒜 d.h d.𝒪.hasOrbitEnds d.D₀ (le_refl 2) 0 d.𝒱 (pointConAt hp 𝒜) pts_subset_marked d.c).incl x) = d.c.incl (x : d.X₁) :=
  congrArg d.c.incl ((congrArg (· + (x : d.X₁)) (map_zero (cutShift d.c (floorShiftMap 𝒜 d.h d.D₀ (le_refl 2) 0 (X.floorLevAt p.2))))).trans (zero_add _))

/-- **A vector `v` of the space of maps has the variables `w`** of the floor at `p`. -/
def IsVar (v : X.Sp 0) (w : X.𝓕.DefPar × Dom ((X.ptEnds p.2).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 d.h) (le_refl 2)) : Prop :=
  v.2 = w.1 ∧ ∀ y ∉ (endSystem δ X.hB).pts, derMap X.𝓕.𝔅 X.L p.1.2.2 y v.1.2.2 = cvT X.N (fullEv 0 (isMatched_mapBundle 𝒜 d.h) (d.D₀.fields 𝒜 d.h) (le_refl 2) y w.2)

end PtChoice

/-! ## 3. The derivative of a transition in the variables of the floors -/

section Transfer

variable [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] [IsEmpty (Fin X'.B.top)] [IsEmpty (FloorNode X'.B)] [IsEmpty (IfacePair X'.B)]
  {𝒜 : Ambient J (emC X.L)} {𝒜' : Ambient J (emC X'.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {ray : X.Srf.S → E2} {ray' : X'.Srf.S → E2}
  {l : List (endSystem δ X.hB).Γ} {l' : List (endSystem δ X'.hB).Γ} (d : PtChoice hp' 𝒜' 𝔉 ray' l') {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}

/-- **The derivative of the transition in the variables of the floors**, along a curve which is differentiable on the level `1`. -/
theorem _root_.SFT.Perturbation.Change.related_of_curve_pt (C : Perturbation.Change X X' hp' Φ₀) (hT : X.B.top = 0) (hT' : X'.B.top = 0) (D : X.FormData) {q : ℝ → X.Sp 1} {q' : X.Sp 1}
    (h0 : X.Sp.toBase 1 (q 0) = X.center) (hq : HasDerivAt q q' 0) (hm : ∀ᶠ t in 𝓝 (0 : ℝ), X.Sp.toBase 1 (q t) ∈ X.O) {w' : X'.Sp 0} (hf : HasDerivAt (fun t => C.f (X.Sp.toBase 1 (q t))) w' 0)
    {w₁ : DomX X 𝒜 h} {w₂ : X'.𝓕.DefPar × Dom ((X'.ptEnds p₀'.2).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜' d.h) (le_refl 2)} (h1 : IsVarOf D₀ (X.Sp.toBase 1 q') w₁) (h2 : d.IsVar w' w₂) :
    IsRelatedAlong 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) h d.h D₀ d.D₀ (le_refl 2) 0 X.B.special X.𝓕.domainVar d.𝒱 X.floorLev w₁ w₂ 0 := by
  obtain ⟨r, η, k1, k2, k3, k4⟩ := C.exists_velocity_pt X.nodalPts_eq_empty X'.nodalPts_eq_empty hT hT' D d.smooth h0 hq hm hf
  rw [h1.1, h2.1, ← d.var] at k3
  refine ⟨fun _ => r, η, k1, k2, k3, fun y hy => (cvT X'.N).injective ?_⟩
  have hy' : y ∉ X.B.punct := fun h3 => hy ((mem_pts_iff X.hB).2 (Or.inl h3))
  have hu : X.B.u y = uAt hp' ((isoPt X'.nodalPts_eq_empty Φ₀).φ y) := u_isoPt X'.nodalPts_eq_empty Φ₀ hy'
  have e1 : derMap X.𝓕.𝔅 X.L X.v₀ y (X.Sp.toBase 1 q').1.2.2 + X.Srf.d (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀) y (η y) =
      cvT X.N (fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y w₁.2 + tanField (emC X.L) X.B.a X.B.u η y) := by
    rw [map_add, h1.2 y hy, d_mapOf_centre 𝒜 h η hy]
  have e2 : (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 = X.L.emb (X.B.u y) := congrArg Prod.snd (X.h₀.1 y hy')
  have e3 : 𝒜.aP (emC X.L (X.B.u y)) (fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y w₁.2 + tanField (emC X.L) X.B.a X.B.u η y) = _ :=
    (map_add _ _ _).trans (congrArg₂ (· + ·) (aP_fullEv 𝒜 h (le_refl 2) 0 D₀ w₁.2 hy) (aP_d_ambMap 𝒜 ((h.smooth y hy).1.mdifferentiableAt (by simp)) ((h.smooth y hy).2.mdifferentiableAt (by simp)) _))
  have e4 := k4 y hy'
  rw [e1, e2, cvT_tanG_pt 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) C.smooth_Θ C.Θ_emb hu e3 r, h2.2 _ fun h3 => hy (((compatOn_isoPt X.nodalPts_eq_empty X'.nodalPts_eq_empty Φ₀).pts y).2 h3)] at e4
  refine e4.trans (congrArg (fun z => cvT X'.N (tanG (isoPt X'.nodalPts_eq_empty Φ₀) 𝒜 𝒜' (uAt hp') y z)) ?_)
  rw [zero_smul, sub_zero, add_assoc]
  rfl

/-! ## 4. The punctures -/

variable {r : ℝ} (hr : ∀ y ∉ X.B.punct, X.B.a y = (X'.glued p₀' hp').data.a (ChartData.pr p₀' ((isoPt X'.nodalPts_eq_empty Φ₀).φ y)) + r)

include hr in
theorem shift_isoPt : ∀ y ∉ (endSystem δ X.hB).pts, X.B.a y = aAt hp' ((isoPt X'.nodalPts_eq_empty Φ₀).φ y) + (fun _ : X.Srf.S => r) y := fun y hy => hr y fun h => hy ((mem_pts_iff X.hB).2 (Or.inl h))

theorem u_isoPt' : ∀ y ∉ (endSystem δ X.hB).pts, X.B.u y = uAt hp' ((isoPt X'.nodalPts_eq_empty Φ₀).φ y) := fun _ hy => u_isoPt X'.nodalPts_eq_empty Φ₀ fun h => hy ((mem_pts_iff X.hB).2 (Or.inl h))

variable (𝒜 h) in
/-- The punctures of the two buildings. -/
def ptPt : (endSystem δ X.hB).Γ → (X'.ptEnds p₀'.2).Γ := (along_map (compatOn_isoPt X.nodalPts_eq_empty X'.nodalPts_eq_empty Φ₀) 𝒜 (IsLocallyConstant.const r) (shift_isoPt hr) u_isoPt' h d.h).pt

theorem ptPt_val (x : (endSystem δ X.hB).Γ) : (ptPt 𝒜 h d hr x).1 = (isoPt X'.nodalPts_eq_empty Φ₀).φ x.1 := rfl

/-- **The orders of the punctures** correspond to each other. -/
theorem order_point (h1 : l'.map (fun x => x.1) = (l.map fun x => x.1).map (isoPt X'.nodalPts_eq_empty Φ₀).φ) : l' = l.map (ptPt 𝒜 h d hr) := by
  refine List.map_injective_iff.2 Subtype.val_injective (h1.trans ?_)
  exact (List.map_map (f := fun x : (endSystem δ X.hB).Γ => x.1) (g := (isoPt X'.nodalPts_eq_empty Φ₀).φ) (l := l)).trans (List.map_map (f := ptPt 𝒜 h d hr) (g := Subtype.val) (l := l)).symm

/-- **Coordinates with corresponding markers** have the same markers. -/
theorem angle_point {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} (hm : 𝒪.Marked ray)
    (h1 : ∀ y ∈ X.B.punct, ∃ s : ℝ, 0 < s ∧ X'.Srf.rotL ((isoPt X'.nodalPts_eq_empty Φ₀).φ y) (X'.turn p₀' ((isoPt X'.nodalPts_eq_empty Φ₀).φ y)) (ray' ((isoPt X'.nodalPts_eq_empty Φ₀).φ y)) = s • (isoPt X'.nodalPts_eq_empty Φ₀).D y (ray y)) (x : (endSystem δ X.hB).Γ) :
    Angle (𝒪.φ x) ((isoPt X'.nodalPts_eq_empty Φ₀).chart (d.𝒪.φ (ptPt 𝒜 h d hr x))) 0 := by
  have h2 : (d.𝒪.pull (compatOn_isoPt X.nodalPts_eq_empty X'.nodalPts_eq_empty Φ₀) 𝒜 (IsLocallyConstant.const r) (shift_isoPt hr) u_isoPt' h d.h).Marked ray := fun x => by
    obtain ⟨s, hs, e1⟩ := h1 x.1 x.2
    obtain ⟨t, ht, e2⟩ := d.marked (ptPt 𝒜 h d hr x)
    refine ⟨s⁻¹ * t, mul_pos (inv_pos.2 hs) ht, ?_⟩
    refine (NodedSurface.Iso.dφ_chart (isoPt X'.nodalPts_eq_empty Φ₀) (d.𝒪.end_ (ptPt 𝒜 h d hr x)).end_.hol (ray x.1)).trans ?_
    have e3 := (congrArg (fun v => (X'.Srf.withJ (X'.strJ p₀'.2)).dφ (d.𝒪.φ (ptPt 𝒜 h d hr x)) ((isoPt X'.nodalPts_eq_empty Φ₀).φ x.1) v) e1).symm.trans e2
    rw [map_smul] at e3
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [Complex.ofReal_mul, Complex.ofReal_inv, ← e3, Complex.real_smul]
    exact (inv_mul_cancel_left₀ hs0 _).symm
  exact hm.angle h2 x

/-! ## 5. The orientations -/

variable [CompactSpace Q] {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁)
  {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} (hU : 𝒪.Uses 𝔉 0) (hn : l.Nodup) (hl : ∀ x, x ∈ l) (hn' : l'.Nodup) (hl' : ∀ x, x ∈ l')

include hr in
/-- **`floorSurfOr_transfer` for a chart and a point of another chart.** -/
theorem floorSurfOr_point (hT : X.B.top = 0) (hT' : X'.B.top = 0) (hs : SameAreas (X'.𝓕.agrees_parO p₀') H X'.B.u (X'.glued p₀' hp').data.u) (e₁ : l' = l.map (ptPt 𝒜 h d hr)) (hϑ : ∀ x, Angle (𝒪.φ x) ((isoPt X'.nodalPts_eq_empty Φ₀).chart (d.𝒪.φ (ptPt 𝒜 h d hr x))) 0)
    (M : CutKer c ≃L[ℝ] d.Dm)
    (hM : ∀ x, IsRelatedAlong 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) h d.h D₀ d.D₀ (le_refl 2) 0 X.B.special X.𝓕.domainVar d.𝒱 X.floorLev (c.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked c).incl x))
      (d.c.incl ((floorSplit 𝒜' d.h d.𝒪.hasOrbitEnds d.D₀ (le_refl 2) 0 d.𝒱 (pointConAt hp' 𝒜') pts_subset_marked d.c).incl (M x))) 0) :
    Moves M (floorSurfOr 𝒜 h D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked (X.pointCon_isTransversal 𝒜 h) c (oneFloorOr X.B.top) hU hn hl) (d.or hn' hl') (FormRel 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) h d.h (le_refl 2) 0) := by
  haveI : Nonempty X.Srf.S := ⟨(X.A.nonempty 0).choose⟩
  haveI : Nonempty (X'.Srf.withJ (X'.strJ p₀'.2)).S := ⟨(X'.A.nonempty 0).choose⟩
  have H := floorSurfOr_transfer_fin 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) (compatOn_isoPt X.nodalPts_eq_empty X'.nodalPts_eq_empty Φ₀) (IsLocallyConstant.const r) (shift_isoPt hr) u_isoPt' h d.h D₀ d.D₀ (le_refl 2) 0 X.𝓕.domainVar d.𝒱
    (𝓁 := X.floorLev) (𝓁' := X'.floorLevAt p₀'.2) (X.pointCon 𝒜) (pointConAt hp' 𝒜') pts_subset_marked pts_subset_marked (X.pointCon_isTransversal 𝒜 h) d.trans c d.c hU d.uses (Z₀ := X.B.special) (Z₀' := X'.B.special)
  have a1 : ∀ y, (isoPt X'.nodalPts_eq_empty Φ₀).φ y ∈ (X'.floorLevAt p₀'.2).cyl ↔ y ∈ X.floorLev.cyl := fun y => cyl_isoPt X'.nodalPts_eq_empty Φ₀ hs y
  have a2 := H a1
  have a3 := a2 (X.splitsOff_cyl hT) (d.splitsOff hT') X.finite_special X.pts_subset_special (Set.ext fun y => (mem_special_isoPt X.nodalPts_eq_empty X'.nodalPts_eq_empty Φ₀ y).symm)
  have a4 := a3 (X.marked_eq 𝒜) (X'.marked_eq 𝒜') X.condPts_notSpecial X'.condPts_notSpecial
  have a5 := fun hh => a4 X.holFields_marked' (X'.holFields_point d.𝒱) hn hl hh hn' hl'
  have a6 := a5 e₁
  have a7 := a6 hϑ (t := 0)
  have a8 := a7 M
  have a9 := a8 hM
  exact a9

include hr in
/-- **The orientation of a chart and the orientation at a point of another chart.** `Q` is an isomorphism of the variables such that `Λ (P q)` and `Q q` describe the same variation, `P = 1 + N` unipotent with compact `N`. -/
theorem chartOr_point (hD : CutVanishes D₀ X.condPts) (hT : X.B.top = 0) (hT' : X'.B.top = 0) (hs : SameAreas (X'.𝓕.agrees_parO p₀') H X'.B.u (X'.glued p₀' hp').data.u) (e₁ : l' = l.map (ptPt 𝒜 h d hr))
    (hϑ : ∀ x, Angle (𝒪.φ x) ((isoPt X'.nodalPts_eq_empty Φ₀).chart (d.𝒪.φ (ptPt 𝒜 h d hr x))) 0) (Q₀ : (KSrc X 𝒜 h) 0 ≃L[ℝ] d.Dm) {N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0} (n1 : ∀ q, N (N q) = 0) (n2 : IsCompactOperator N)
    (hM : ∀ q, IsRelatedAlong 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) h d.h D₀ d.D₀ (le_refl 2) 0 X.B.special X.𝓕.domainVar d.𝒱 X.floorLev (X.lamOp 𝒜 h (unip N n1 q)) (d.c.incl (Q₀ q : d.X₁)) 0) :
    Moves Q₀ (chartOr c hD hU hn hl) (d.or hn' hl') (FormRel 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) h d.h (le_refl 2) 0) := by
  let R : (KSrc X 𝒜 h) 0 ≃L[ℝ] CutKer c := (unip N n1).trans (floorIso c hD)
  have h1 : ∀ q, (R.symm.trans Q₀) (floorIso c hD (unip N n1 q)) = Q₀ q := fun q => congrArg Q₀ (R.symm_apply_apply q)
  refine (floorSurfOr_point d hr c hU hn hl hn' hl' hT hT' hs e₁ hϑ (R.symm.trans Q₀) fun x => ?_).through_left n1 n2 h1
  exact related_congr 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) h d.h D₀ d.D₀ (le_refl 2) 0 X.𝓕.domainVar d.𝒱 (hM (R.symm x)) (incl_split_of c 𝒪.hasOrbitEnds hD (R.apply_symm_apply x).symm) (d.incl_split _)

end Transfer

/-! ## 6. The decorations -/

section Deco

variable [CompactSpace Q] {bp : orbits H → Q} {hX : X.IsFull} {hX' : X'.IsFull}

theorem D_toPt {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')) (y : X.Srf.S) (v : E2) : (toPt Φ₀).φ.D y v = Φ₀.φ.D (ChartData.pr X.center y) (prD X.center y v) := by
  have h1 := NodedSurface.Iso.D_trans X.exists_isoCenter.choose.φ Φ₀.φ y
  have h2 : X.exists_isoCenter.choose.φ.D y = prD X.center y := D_centre X X.exists_isoCenter.choose_spec y
  have h3 : (toPt Φ₀).φ.D y v = Φ₀.φ.D (X.exists_isoCenter.choose.φ.φ y) (X.exists_isoCenter.choose.φ.D y v) := congrArg (fun T : E2 →L[ℝ] E2 => T v) h1
  rw [h3, h2, X.exists_isoCenter.choose_spec y]

private theorem turn_center_pt {X : ChartData δ} (x : X.Srf.S) : X.turn X.center x = 0 := by
  by_cases h : x ∈ X.B.neg ∪ X.B.pos
  · rw [show X.turn X.center x = X.turn X.center (⟨x, h⟩ : FreePunct X.B).1 from rfl, turn_eq, sub_self, mul_zero, zero_div]
  · exact dif_neg h

private theorem decoMap_L_center_pt [CompactSpace Q] {bp : orbits H → Q} {X : ChartData δ} (x : X.Srf.S) (v : E2) : (decoMap bp X.center_mem).L x v = MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) x v := by
  change prD X.center x (X.Srf.rot x (X.turn X.center x) v) = _
  rw [turn_center_pt, show X.Srf.rot x 0 v = v by simp [NodedSurface.rot]]
  rfl

/-- **The decorations at the centre of `X` and at the point `p₀'` of `X'`**, if they correspond to each other under `Φ₀`: the orders of the punctures, and the rays up to positive factors. The rays at `p₀'` are those of the centre of `X'`, turned by the angle of the chart. -/
theorem ends_point {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} (hN' : (NodedSurface.sigma X'.Y).nodalPts = ∅) {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} {d : NumDeco bp (bld X.hB)} {d' : NumDeco bp (bld X'.hB)}
    (e : transport bp hp' d'.cls = DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ₀ (transport bp X.center_mem d.cls)) :
    d'.toDeco.ends = d.toDeco.ends.map (isoPt hN' Φ₀).φ ∧ ∀ y, (bld X.hB).IsFree y → ∃ s : ℝ, 0 < s ∧ X'.Srf.rotL ((isoPt hN' Φ₀).φ y) (X'.turn p₀' ((isoPt hN' Φ₀).φ y)) (d'.ray ((isoPt hN' Φ₀).φ y)) = s • (isoPt hN' Φ₀).D y (d.ray y) := by
  let F : DecoMap bp (bld X.hB) (X'.glued p₀' hp') := (decoMap bp X.center_mem).comp (DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ₀)
  let G : DecoMap bp (bld X'.hB) (X'.glued p₀' hp') := decoMap bp hp'
  have hF : ∀ y, F.f y = ChartData.pr p₀' ((isoPt hN' Φ₀).φ y) := fun y => ((pr_isoPt hN' Φ₀ y).trans (toPt_apply Φ₀ y)).symm
  obtain ⟨d'', h1⟩ := F.exists_rel d
  have h2 : F.map d.cls = d''.cls := (DecoMap.map_mk_iff F).2 h1
  have h3 : G.Rel d' d'' := (DecoMap.map_mk_iff G).1 (e.trans ((DecoMap.map_comp (decoMap bp X.center_mem) (DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ₀) d.cls).symm.trans h2))
  have key : ∀ {l : List X.Srf.S} {l' : List X'.Srf.S}, l'.map (ChartData.pr p₀') = l.map F.f → l' = l.map (isoPt hN' Φ₀).φ := fun {l l'} h => by
    refine List.map_injective_iff.2 (pr_injective hN' hp') (h.trans ?_)
    exact (List.map_congr_left fun y _ => hF y).trans (List.map_map (f := fun y => (isoPt hN' Φ₀).φ y) (g := ChartData.pr p₀') (l := l)).symm
  refine ⟨?_, fun y hy => ?_⟩
  · change d'.P ++ d'.N = (d.P ++ d.N).map _
    exact (congrArg₂ (· ++ ·) (key (h3.2.1.symm.trans h1.2.1)) (key (h3.1.symm.trans h1.1))).trans List.map_append.symm
  · obtain ⟨r, hr, k1⟩ := h1.2.2.2 y hy
    have hy' : (bld X'.hB).IsFree ((isoPt hN' Φ₀).φ y) := hy.elim (fun h => Or.inl ((mem_pos_isoPt hN' Φ₀ y).1 h)) fun h => Or.inr ((mem_neg_isoPt hN' Φ₀ y).1 h)
    obtain ⟨r', hr', k2⟩ := h3.2.2.2 _ hy'
    have k3 : d''.ray (F.f y) = d''.ray (G.f ((isoPt hN' Φ₀).φ y)) := congrArg d''.ray (hF y)
    have k4 : F.L y (d.ray y) = prD p₀' ((isoPt hN' Φ₀).φ y) ((isoPt hN' Φ₀).D y (d.ray y)) := by
      refine Eq.trans ?_ (D_isoPt hN' Φ₀ y (d.ray y)).symm
      rw [D_toPt]
      exact congrArg (Φ₀.φ.D (ChartData.pr X.center y)) (decoMap_L_center_pt (bp := bp) y (d.ray y))
    have k5 : r • prD p₀' ((isoPt hN' Φ₀).φ y) ((isoPt hN' Φ₀).D y (d.ray y)) = r' • prD p₀' ((isoPt hN' Φ₀).φ y) (X'.Srf.rotL ((isoPt hN' Φ₀).φ y) (X'.turn p₀' ((isoPt hN' Φ₀).φ y)) (d'.ray ((isoPt hN' Φ₀).φ y))) := by
      rw [← k4]; exact k1.symm.trans (k3.trans k2)
    refine ⟨r'⁻¹ * r, mul_pos (inv_pos.2 hr') hr, (MultiDisks.D_bijective (X'.𝓕.agrees_parO p₀') (mem_dom_all hN' hp' ((isoPt hN' Φ₀).φ y))).1 ?_⟩
    change prD p₀' _ _ = prD p₀' _ _
    rw [mul_smul, map_smul, map_smul, k5, smul_smul, inv_mul_cancel₀ hr'.ne', one_smul]

end Deco

end ChartData

end SFT
