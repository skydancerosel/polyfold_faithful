import SFT.Orientation.PointConstraint
import SFT.Orientation.RelatedPush
import SFT.Orientation.PointNear

/-!
# The choices at the points near the centre of a chart

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4, §18.3 and §18.4.

`X` and `X'` are charts with one floor, `p₀'` is a point of `X'`, and `Φ₀` is an isomorphism from the centre of `X` to the building at `p₀'`.

* `ChartData.nonempty_ptChoice`: the choices at `p₀'` exist, if the constraints are transversal there. The coordinates at the punctures are those of the centre of `X`.
* `ChartData.exists_iso_point`: the isomorphism of the variables at the centre of `X` and at `p₀'`.
* **`ChartData.isVar_of_related`**: the derivative of the transition has the variables given by the relation, if they satisfy the constraints and have the levels `0`.
* `CentreSetup.differentiableAt_value`: the values `(a, u)(y)` are differentiable functions of the point near the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

/-! ## 1. The data of a point, from the data of the centre of another chart -/

namespace ChartData

variable {X X' : ChartData δ} [IsEmpty (Fin X'.B.top)] [IsEmpty (FloorNode X'.B)] [IsEmpty (IfacePair X'.B)] {𝒜' : Ambient J (emC X'.L)} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

/-- **The choices at a point `p₀'` of `X'`** whose building is isomorphic to the centre of a chart `X`. The coordinates at the punctures are those of the centre of `X`. -/
theorem nonempty_ptChoice {ray : X.Srf.S → E2} {ray' : X'.Srf.S → E2} {l' : List (endSystem δ X'.hB).Γ} (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u)
    (hT : X.B.top = 0) {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} (hU : 𝒪.Uses 𝔉 0) (hm : 𝒪.Marked ray)
    (hr : ∀ y ∈ X.B.punct, ∃ s : ℝ, 0 < s ∧ X'.Srf.rotL ((isoPt X'.nodalPts_eq_empty Φ₀).φ y) (X'.turn p₀' ((isoPt X'.nodalPts_eq_empty Φ₀).φ y)) (ray' ((isoPt X'.nodalPts_eq_empty Φ₀).φ y)) = s • (isoPt X'.nodalPts_eq_empty Φ₀).D y (ray y))
    (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) (ht : PointCon.IsTransversal (W := X'.ptEnds p₀'.2) (𝓁 := X'.floorLevAt p₀'.2) (emC X'.L) (aAt hp') (uAt hp') (pointConAt hp' 𝒜')) : Nonempty (PtChoice hp' 𝒜' 𝔉 ray' l') := by
  let e := isoPt X'.nodalPts_eq_empty Φ₀
  obtain ⟨r, hr0⟩ := exists_shiftPt X'.nodalPts_eq_empty Φ₀ hT
  have hc : CompatOn e.symm (X'.ptEnds p₀'.2) (endSystem δ X.hB) := (compatOn_isoPt hN X'.nodalPts_eq_empty Φ₀).symm
  have hy1 : ∀ y ∉ (X'.ptEnds p₀'.2).pts, e.symm.φ y ∉ X.B.punct := fun y hy h1 => hy ((hc.pts y).2 ((mem_pts_iff X.hB).2 (Or.inl h1)))
  have hy2 : ∀ y, e.φ (e.symm.φ y) = y := fun y => e.φ.apply_symm_apply y
  have ha : ∀ y ∉ (X'.ptEnds p₀'.2).pts, aAt hp' y = X.B.a (e.symm.φ y) + (fun _ : X'.Srf.S => -r) y := fun y hy => by
    have h1 := hr0 _ (hy1 y hy)
    rw [hy2] at h1
    rw [h1, add_neg_cancel_right]; rfl
  have hu : ∀ y ∉ (X'.ptEnds p₀'.2).pts, uAt hp' y = X.B.u (e.symm.φ y) := fun y hy => by
    have h1 := u_isoPt X'.nodalPts_eq_empty Φ₀ (hy1 y hy)
    rw [hy2] at h1; exact h1.symm
  have hl : IsLocallyConstant (fun _ : X'.Srf.S => -r) := IsLocallyConstant.const _
  have hD : (X'.ptEnds p₀'.2).D = ∅ := eq_empty_of_forall_notMem fun z => Sym2.ind (fun x y h1 => notMem_empty x (X'.nodalPts_eq_empty ▸ (⟨_, h1.1, Sym2.mem_mk_left _ _⟩ : x ∈ (NodedSurface.sigma X'.Y).nodalPts))) z
  have h' : (X'.ptEnds p₀'.2).IsSmoothCylMap J.Jtilde (aAt hp') (uAt hp') := EndSystem.IsSmoothCylMap.pull hc (c₀ := -r) ha hu h hD
  obtain ⟨D₁⟩ := nonempty_punctChoice h'
  obtain ⟨D₀, -, hD₀⟩ := exists_cutVanishes D₁ X'.condPts_finite fun y hy hy' => X'.condPts_notMem hy (Or.inl hy')
  obtain ⟨c, -⟩ := ConstraintCut.exists_ofKer ((pointConAt hp' 𝒜').conV_surjective (V := X'.𝓕.DefPar) 𝒜' h' D₀ (le_refl 2) 0 ht)
  refine ⟨{ h := h', D₀ := D₀, cut := hD₀, smooth := smoothJ_strJ hp', 𝒱 := varAt hp', var := varAt_eq hp' _, trans := ht, X₁ := _, c := c, 𝒪 := 𝒪.pull hc 𝒜' hl ha hu h' h, uses := hU.pull hc 𝒜' hl ha hu h' h, marked := fun x => ?_ }⟩
  let x₁ : (endSystem δ X.hB).Γ := (along_map hc 𝒜' hl ha hu h' h).pt x
  have hx : e.φ x₁.1 = x.1 := hy2 x.1
  obtain ⟨t, ht0, e2⟩ := hm x₁
  obtain ⟨s, hs, e1⟩ := hr x₁.1 x₁.2
  refine ⟨s * t, mul_pos hs ht0, ?_⟩
  have e3 : X'.Srf.rotL x.1 (X'.turn p₀' x.1) (ray' x.1) = s • e.D x₁.1 (ray x₁.1) := by rw [← hx]; exact e1
  have e4 : e.symm.D x.1 (e.D x₁.1 (ray x₁.1)) = ray x₁.1 := by rw [← hx]; exact NodedSurface.Iso.D_symm_apply e x₁.1 _
  refine (NodedSurface.Iso.dφ_chart e.symm (𝒪.end_ x₁).end_.hol _).trans ?_
  have e5 : e.symm.D x.1 (X'.Srf.rotL x.1 (X'.turn p₀' x.1) (ray' x.1)) = s • ray x₁.1 := by rw [e3, map_smul, e4]
  refine (congrArg (X.Srf.dφ (𝒪.φ x₁) x₁.1) e5).trans ?_
  rw [map_smul, e2, Complex.real_smul, Complex.ofReal_mul]

section Transfer

variable [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)]
  {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {ray : X.Srf.S → E2} {ray' : X'.Srf.S → E2}
  {l : List (endSystem δ X.hB).Γ} {l' : List (endSystem δ X'.hB).Γ} (d : PtChoice hp' 𝒜' 𝔉 ray' l') {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}

/-- **The isomorphism of the variables** at the centre of `X` and at the point `p₀'` of `X'`. -/
theorem exists_iso_point [CompactSpace Q] {r : ℝ} (hr : ∀ y ∉ X.B.punct, X.B.a y = (X'.glued p₀' hp').data.a (ChartData.pr p₀' ((isoPt X'.nodalPts_eq_empty Φ₀).φ y)) + r) {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    (c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁) {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} (hn : l.Nodup) (hl : ∀ x, x ∈ l) (hn' : l'.Nodup) (hl' : ∀ x, x ∈ l')
    (hT : X.B.top = 0) (hT' : X'.B.top = 0) (hs : SameAreas (X'.𝓕.agrees_parO p₀') H X'.B.u (X'.glued p₀' hp').data.u) (e₁ : l' = l.map (ptPt 𝒜 h d hr)) :
    ∃ M : CutKer c ≃L[ℝ] d.Dm, ∀ x, IsRelatedAlong 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) h d.h D₀ d.D₀ (le_refl 2) 0 X.B.special X.𝓕.domainVar d.𝒱 X.floorLev (c.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked c).incl x))
      (d.c.incl ((floorSplit 𝒜' d.h d.𝒪.hasOrbitEnds d.D₀ (le_refl 2) 0 d.𝒱 (pointConAt hp' 𝒜') pts_subset_marked d.c).incl (M x))) 0 := by
  have : Nonempty X.Srf.S := ⟨(X.A.nonempty 0).choose⟩
  have : Nonempty (X'.Srf.withJ (X'.strJ p₀'.2)).S := ⟨(X'.A.nonempty 0).choose⟩
  have H := exists_iso_relatedAlong_fin 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) (compatOn_isoPt X.nodalPts_eq_empty X'.nodalPts_eq_empty Φ₀) (IsLocallyConstant.const r) (shift_isoPt hr) u_isoPt' h d.h D₀ d.D₀ (le_refl 2) 0 X.𝓕.domainVar d.𝒱
    (𝓁 := X.floorLev) (𝓁' := X'.floorLevAt p₀'.2) (X.pointCon 𝒜) (pointConAt hp' 𝒜') pts_subset_marked pts_subset_marked (X.pointCon_isTransversal 𝒜 h) d.trans c d.c (𝒪 := 𝒪) (𝒪' := d.𝒪) d.uses (Z₀ := X.B.special) (Z₀' := X'.B.special)
  have a1 : ∀ y, (isoPt X'.nodalPts_eq_empty Φ₀).φ y ∈ (X'.floorLevAt p₀'.2).cyl ↔ y ∈ X.floorLev.cyl := fun y => cyl_isoPt X'.nodalPts_eq_empty Φ₀ hs y
  have a2 := H a1 (X.splitsOff_cyl hT) (d.splitsOff hT') X.finite_special X.pts_subset_special (Set.ext fun y => (mem_special_isoPt X.nodalPts_eq_empty X'.nodalPts_eq_empty Φ₀ y).symm)
  have a3 := a2 (X.marked_eq 𝒜) (X'.marked_eq 𝒜') X.condPts_notSpecial X'.condPts_notSpecial
  exact a3 X.holFields_marked' (X'.holFields_point d.𝒱) hn hl e₁ hn' hl'

/-- **The derivative of the transition has the variables given by the relation.** If `w₁` are the variables of the derivative of a curve at the centre of `X` and `w` is related to `w₁`, satisfies the constraints and has the levels `0`, then `w` are the variables of the derivative of the image of the curve. -/
theorem isVar_of_related (C : Perturbation.Change X X' hp' Φ₀) (hT : X.B.top = 0) (hT' : X'.B.top = 0) (D : X.FormData) {q : ℝ → X.Sp 1} {q' : X.Sp 1}
    (h0 : X.Sp.toBase 1 (q 0) = X.center) (hq : HasDerivAt q q' 0) (hm : ∀ᶠ t in 𝓝 (0 : ℝ), X.Sp.toBase 1 (q t) ∈ X.O) {w' : X'.Sp 0} (hf : HasDerivAt (fun t => C.f (X.Sp.toBase 1 (q t))) w' 0)
    {w₁ : DomX X 𝒜 h} {w : X'.𝓕.DefPar × Dom ((X'.ptEnds p₀'.2).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜' d.h) (le_refl 2)} (h1 : IsVarOf D₀ (X.Sp.toBase 1 q') w₁)
    (hw : IsRelatedAlong 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) h d.h D₀ d.D₀ (le_refl 2) 0 X.B.special X.𝓕.domainVar d.𝒱 X.floorLev w₁ w 0) (hw1 : (pointConAt hp' 𝒜').conV 𝒜' d.h d.D₀ (le_refl 2) 0 X'.𝓕.DefPar w = 0)
    (hw2 : (X'.floorLevAt p₀'.2).lev 0 (isMatched_mapBundle 𝒜' d.h) (d.D₀.fields 𝒜' d.h) (le_refl 2) w.2 = 0) : d.IsVar w' w := by
  have : Nonempty X.Srf.S := ⟨(X.A.nonempty 0).choose⟩
  have : Nonempty (X'.Srf.withJ (X'.strJ p₀'.2)).S := ⟨(X'.A.nonempty 0).choose⟩
  let e := isoPt X'.nodalPts_eq_empty Φ₀
  obtain ⟨r₀, hr0⟩ := exists_shiftPt X'.nodalPts_eq_empty Φ₀ hT
  have hc := compatOn_isoPt X.nodalPts_eq_empty X'.nodalPts_eq_empty Φ₀
  have hZZ : e.φ ⁻¹' X'.B.special = X.B.special := Set.ext fun y => (mem_special_isoPt X.nodalPts_eq_empty X'.nodalPts_eq_empty Φ₀ y).symm
  obtain ⟨r, η, k1, k2, k3, k4⟩ := C.exists_velocity_pt X.nodalPts_eq_empty X'.nodalPts_eq_empty hT hT' D d.smooth h0 hq hm hf
  rw [h1.1, ← d.var] at k3
  obtain ⟨w₂, j1, j2⟩ := exists_of_values_fin hc (IsLocallyConstant.const r₀) (shift_isoPt hr0) u_isoPt' (X'.floorLevAt p₀'.2) hZZ X'.pts_subset_special pts_subset_marked hw w'.2 r k1 k2 k3
  have hv : d.IsVar w' w₂ := by
    refine ⟨j1.symm, fun y' hy' => ?_⟩
    obtain ⟨y, rfl⟩ : ∃ y, e.φ y = y' := e.φ.surjective y'
    have hy : y ∉ (endSystem δ X.hB).pts := fun h3 => hy' ((hc.pts y).1 h3)
    have hy1 : y ∉ X.B.punct := fun h3 => hy ((mem_pts_iff X.hB).2 (Or.inl h3))
    have hu : X.B.u y = uAt hp' (e.φ y) := u_isoPt X'.nodalPts_eq_empty Φ₀ hy1
    have e1 : derMap X.𝓕.𝔅 X.L X.v₀ y (X.Sp.toBase 1 q').1.2.2 + X.Srf.d (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀) y (η y) =
        cvT X.N (fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y w₁.2 + tanField (emC X.L) X.B.a X.B.u η y) := by
      rw [map_add, h1.2 y hy, d_mapOf_centre 𝒜 h η hy]
    have e2 : (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 = X.L.emb (X.B.u y) := congrArg Prod.snd (X.h₀.1 y hy1)
    have e3 : 𝒜.aP (emC X.L (X.B.u y)) (fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y w₁.2 + tanField (emC X.L) X.B.a X.B.u η y) = _ :=
      (map_add _ _ _).trans (congrArg₂ (· + ·) (aP_fullEv 𝒜 h (le_refl 2) 0 D₀ w₁.2 hy) (aP_d_ambMap 𝒜 ((h.smooth y hy).1.mdifferentiableAt (by simp)) ((h.smooth y hy).2.mdifferentiableAt (by simp)) _))
    have e4 := k4 y hy1
    rw [e1, e2, cvT_tanG_pt 𝒜 𝒜' e C.smooth_Θ C.Θ_emb hu e3 r, add_assoc] at e4
    exact e4.trans (congrArg (cvT X'.N) (j2 y hy).symm)
  have hr2 := Perturbation.Change.related_of_curve_pt d C hT hT' D h0 hq hm hf h1 hv
  have g0 : C.f (X.Sp.toBase 1 (q 0)) = p₀' := (congrArg C.f h0).trans C.f_center
  have hpt : Tendsto (fun t => X.Sp.toBase 1 (q t)) (𝓝 0) (𝓝 X.center) := h0 ▸ ((X.Sp.toBase 1).continuous.continuousAt.comp hq.continuousAt).tendsto
  have hm' : ∀ᶠ t in 𝓝 (0 : ℝ), C.f (X.Sp.toBase 1 (q t)) ∈ X'.O := by
    filter_upwards [hpt.eventually C.eventually_iso, hm] with t h1 h2 using (h1 h2).2.2.choose
  have e5 : w = w₂ := IsRelatedAlong.eq_fin hc (IsLocallyConstant.const r₀) (shift_isoPt hr0) u_isoPt' d.𝒪.hasOrbitEnds (d.splitsOff hT') hZZ (X'.marked_eq 𝒜') (X'.holFields_point d.𝒱) d.trans hw1 (d.conV_eq_zero g0 hf hm' hv) hw2 (d.lev_eq_zero g0 hf hm' hv) hw hr2
  rw [e5]; exact hv

end Transfer

end ChartData

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

namespace CentreSetup

variable {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-! ## 2. The values of the maps are differentiable functions of the parameters -/

/-- The parameters of the maps in the domain of the parametrization by sections. -/
def parSet : Set ((KSrc S.T.i.X S.𝒜 S.h) 0) := {p | SecSp.par (kerIncl S.T.i.X S.𝒜 S.h 0 p.1.2.2) ∈ S.C.M.O}

theorem isOpen_parSet : IsOpen S.parSet :=
  S.C.M.isOpen_O.preimage (SecSp.continuous_par.comp ((kerIncl S.T.i.X S.𝒜 S.h 0).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))))

theorem kcen_mem_parSet : kcen S.T.i.X S.𝒜 S.h ∈ S.parSet := by
  have h1 : SecSp.par (kerIncl S.T.i.X S.𝒜 S.h 0 (kcen S.T.i.X S.𝒜 S.h).1.2.2) = ZSp.par S.T.i.X.v₀ :=
    congrArg (fun q : (PSrc S.T.i.X S.𝒜 S.h) 0 => SecSp.par q.1.2.2) (inclK_kcen S.C)
  change _ ∈ S.C.M.O
  rw [h1]; exact S.C.M.mem_O

/-- **The value of the map with the parameter `p` at a point `y`** is a differentiable function of `p`, on the level `0`. -/
theorem differentiableAt_value {p : (KSrc S.T.i.X S.𝒜 S.h) 0} (hp : p ∈ S.parSet) {y : S.T.i.X.Srf.S} (hy : y ∉ S.T.i.X.B.punct) :
    DifferentiableAt ℝ (fun p' => mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB (S.pt p').1.2.2 y) p := by
  let K : (KSrc S.T.i.X S.𝒜 S.h) 0 →L[ℝ] (SecSp S.𝒜 S.h) 0 := kerIncl S.T.i.X S.𝒜 S.h 0 ∘L (ContinuousLinearMap.snd ℝ _ _) ∘L (ContinuousLinearMap.snd ℝ _ _) ∘L (ContinuousLinearMap.fst ℝ _ _)
  let P : (SecSp S.𝒜 S.h) 0 →L[ℝ] NPar S.T.i.X.B := { toFun := SecSp.par, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, cont := SecSp.continuous_par }
  have h1 : (fun p' => mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB (S.pt p').1.2.2 y) =ᶠ[𝓝 p] fun p' => cvT S.T.i.X.N (S.C.S.map S.T.i.X.B.a y (S.C.D.fld S.𝒜 (P (K p')) y + SecSp.valL S.𝒜 S.h y (K p'))) := by
    filter_upwards [S.isOpen_parSet.mem_nhds hp] with p' hp'
    rw [pt, SecCoord.fwd_inclK]
    exact S.C.M.mapOf_fwd _ hp' y hy
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
  have h2 : Differentiable ℝ (S.C.S.map S.T.i.X.B.a y) := by
    have h3 : ContDiff ℝ ∞ (S.C.S.map S.T.i.X.B.a y) := (contDiff_const.add contDiff_fst).prodMk (S.C.S.F.smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)))
    exact h3.differentiable (by simp)
  have h4 : Differentiable ℝ fun m => S.C.D.fld S.𝒜 m y := (S.C.D.contDiff_fld S.𝒜 hy).differentiable (by simp)
  exact (cvT S.T.i.X.N).differentiableAt.comp p ((h2 _).comp p (((h4 _).comp p (P ∘L K).differentiableAt).add ((SecSp.valL S.𝒜 S.h y) ∘L K).differentiableAt))

end CentreSetup

end SFT
