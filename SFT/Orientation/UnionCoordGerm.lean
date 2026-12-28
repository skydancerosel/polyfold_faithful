import SFT.Orientation.UnionCoord
import SFT.Orientation.FloorCoordForms

/-!
# The variations and the forms of a building and of its parts, for the choices at the centres

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and 18.3.

Let `F` be a system of compatible charts at a building with one floor and at parts of it, which can overlap (`UnionSetup`), `𝔤` the germ of the variations, and `S`, `S'` choices for the orientation at the centres `x`, `x_k` in the charts of `F` (`CentreSetup`). So the buildings at `x` and `x_k` have no nodes.

* **`UnionSetup.isRestrVar_dg`**: the variables of `Dg_k(0)w` are the restriction of the variables of `Dg(0)w`: the variations of the domain are equal, and the values differ by one constant in the direction `∂_a`.
* **`UnionSetup.exists_coords`**: the same for the coordinates by `S` and `S'`, after unipotent changes `1 + N`, `1 + N'` of the tangent spaces, `N² = 0`, `N` compact. The changes come from the cut-off functions at the punctures, which are not part of the charts.
* **`UnionSetup.evM_res`**: the form of the restriction of a vector `ζ` of the fibre is the restriction of the form of `ζ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (Ambient tanMap)
open SFT.Perturbation (uOf)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace UnionSetup

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q}
  {x : a.S.A.X.PObj.Level 1} {𝒦 : Type} {F : UnionSetup a x 𝒦} {U : Set (F.X.Var 0)} {G : F.GermDom U} {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : IsSection a.S.A.P a.F}
  {hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} {hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet}

/-! ## 3. The germ and the choices at the centres -/

section Germ

variable (G) (ha hF) (S : CentreSetup a 𝔉 bp hys) (hT : S.T = F.T) (k : 𝒦) (S' : CentreSetup a 𝔉 bp (hyb k)) (hT' : S'.T = F.Tb k)

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
/-- **The variables of the tangent vectors `Dg(0)w` and `Dg_k(0)w`**, for choices `S` and `S'` at `x` and `x_k` in the charts of `F`: the second ones are the restriction of the first ones. -/
theorem isRestrVar_dg (w : F.X.Var 0) {w₁ : DomX F.X (S.withT hT).𝒜 (S.withT hT).h} {w' : DomX (F.Xb k) (S'.withT hT').𝒜 (S'.withT hT').h}
    (h1 : IsVarOf (S.withT hT).D₀ (show F.X.Sp 0 from (((partGerm G ha hF).point hys).transferT (F.T.centrePt F.T.mem hys) ((partGerm G ha hF).dg hys w)).1) w₁)
    (h2 : IsVarOf (S'.withT hT').D₀ (show (F.Xb k).Sp 0 from (((partGerm G ha hF).pointb hyb k).transferT ((F.Tb k).centrePt (F.Tb k).mem (hyb k)) ((partGerm G ha hF).dgb hyb k w)).1) w') :
    IsRestrVar F k (S.withT hT).D₀ (S'.withT hT').D₀ w₁ w' := by
  have i1 : IsEmpty (FloorNode F.B) := (S.withT hT).node
  have i2 : IsEmpty (FloorNode (F.C k)) := (S'.withT hT').node
  exact isRestrVar_of_isVarOf G k w (Eq.mp (congrArg (fun z => IsVarOf (S.withT hT).D₀ z w₁) (dg_eq (G := G) (ha := ha) (hF := hF) (hys := hys) w)) h1) (Eq.mp (congrArg (fun z => IsVarOf (S'.withT hT').D₀ z w') (dgb_eq (G := G) (ha := ha) (hF := hF) (hyb := hyb) k w)) h2)

/-- The variables of a tangent vector `t` are the element `Λ q` of the floor for the coordinates `q` of `t + N t`, `N² = 0`, `N` compact. For the element `Λ q` and the coordinates of `exists_glue_curve` see `CentreSetup.incl_readT`. -/
theorem _root_.SFT.CentreSetup.exists_unip_lam (S : CentreSetup a 𝔉 bp hys) (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) : ∃ N : ↥p.T →L[ℝ] ↥p.T, (∀ t, N (N t) = 0) ∧ IsCompactOperator N ∧
    ∀ t, IsVarOf S.D₀ ((p.transferT (S.T.centrePt S.T.mem hys) t : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) (S.lam (S.M.tan (p.transferT (S.T.centrePt S.T.mem hys) (t + N t)))) :=
  Exists.elim (S.exists_unip_tan p) fun N H => ⟨N, H.1, H.2.1, fun t => Eq.mp (congrArg (IsVarOf S.D₀ _) (S.incl_readT (t + N t))) (H.2.2 t)⟩

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
/-- **The coordinates of the variations by `S` and `S'`.** There are `N`, `N'` with square `0`, compact, on the tangent spaces, so that for all `w` the elements `Λ q`, `Λ' q'` for the coordinates `q`, `q'` of `(1 + N) Dg(0)w` and `(1 + N') Dg_k(0)w` are related by the restriction to the part. -/
theorem exists_coords : ∃ (N : ↥((partGerm G ha hF).point hys).T →L[ℝ] ↥((partGerm G ha hF).point hys).T) (N' : ↥((partGerm G ha hF).pointb hyb k).T →L[ℝ] ↥((partGerm G ha hF).pointb hyb k).T), ((∀ t, N (N t) = 0) ∧ IsCompactOperator N) ∧ ((∀ t, N' (N' t) = 0) ∧ IsCompactOperator N') ∧
    ∀ w, IsRestrVar F k (S.withT hT).D₀ (S'.withT hT').D₀ ((S.withT hT).lam ((S.withT hT).M.tan (((partGerm G ha hF).point hys).transferT (F.T.centrePt F.T.mem hys) ((partGerm G ha hF).dg hys w + N ((partGerm G ha hF).dg hys w)))))
      ((S'.withT hT').lam ((S'.withT hT').M.tan (((partGerm G ha hF).pointb hyb k).transferT ((F.Tb k).centrePt (F.Tb k).mem (hyb k)) ((partGerm G ha hF).dgb hyb k w + N' ((partGerm G ha hF).dgb hyb k w))))) :=
  Exists.elim ((S.withT hT).exists_unip_lam ((partGerm G ha hF).point hys)) fun N H => Exists.elim ((S'.withT hT').exists_unip_lam ((partGerm G ha hF).pointb hyb k)) fun N' H' =>
    ⟨N, N', ⟨H.1, H.2.1⟩, ⟨H'.1, H'.2.1⟩, fun w => isRestrVar_dg G ha hF S hT k S' hT' w (H.2.2 _) (H'.2.2 _)⟩

theorem _root_.Polyfold.SBLocalization.VarGerm.val_transferK_res {𝒦 : Type} {xb : 𝒦 → a.S.A.X.PObj.Level 1} {Z : Type} {W : Z → ScBanach} {f : a.S.A.Obj → a.S.A.W} (𝔤 : PartGerm a.S.A f x xb W) (hxb : ∀ k, a.S.A.X.PObj.levelVal 1 (xb k) ∈ a.S.A.X.PObj.smoothSet) (k : 𝒦) (ζ : ↥(𝔤.point hys).K) :
    ((𝔤.pointb hxb k).transferK (𝔤.pointb hxb k) (𝔤.res hys hxb k ζ)).1 = 𝔤.n k 0 ((𝔤.point hys).transferK (𝔤.point hys) ζ).1 :=
  (congrArg Subtype.val ((𝔤.pointb hxb k).transferK_self_apply (𝔤.res hys hxb k ζ))).trans (congrArg (𝔤.n k 0) (congrArg Subtype.val ((𝔤.point hys).transferK_self_apply ζ)).symm)

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
/-- The restriction of the vectors of the fibre along the germ, in the charts of `F`. -/
theorem res_eq (ζ : ↥((partGerm G ha hF).point hys).K) :
    (show (F.Xb k).Fm 0 from (((partGerm G ha hF).pointb hyb k).transferK ((F.Tb k).centrePt (F.Tb k).mem (hyb k)) ((partGerm G ha hF).res hys hyb k ζ)).1) = F.resb k 0 (show F.X.Fm 0 from (((partGerm G ha hF).point hys).transferK (F.T.centrePt F.T.mem hys) ζ).1) :=
  VarGerm.val_transferK_res (hys := hys) (partGerm G ha hF) hyb k ζ

theorem _root_.SFT.ChartData.isoAt_refl_φ (X : ChartData δ) : (isoAt (X := X) (X' := X) (Building.Iso.refl _)).φ = NodedSurface.Iso.refl _ := NodedSurface.Iso.ext fun y => X.isoAt_refl y

theorem _root_.SFT.ChartData.D_isoAt_refl (X : ChartData δ) (y : X.Srf.S) (v : E2) : (isoAt (X := X) (X' := X) (Building.Iso.refl _)).φ.D y v = v :=
  (congrArg (fun i : NodedSurface.Iso X.Srf X.Srf => i.D y v) X.isoAt_refl_φ).trans (DFunLike.congr_fun (NodedSurface.Iso.D_refl (X := X.Srf) y) v)

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
/-- The value of the form of a vector of the fibre at the centre, in the own chart. -/
theorem _root_.SFT.CentreSetup.value_withT {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S₀ : CentreSetup a 𝔉 bp hy₀) {T : ChartTriv a y₀} (hT : S₀.T = T) (ζ : ↥(T.centrePt T.mem hy₀).K) {y : T.i.X.Srf.S} (hy : y ∉ (endSystem δ T.i.X.hB).pts) (v : E2) :
    ∃ w : ℝ × E, evF 0 y (show T.i.X.Fm 0 from (ζ.1 : (T.centrePt T.mem hy₀).c.F 0)) v = embC T.i.X.L.emb J.Jtilde (T.i.X.B.u y) w ∧ evM (S₀.withT hT).𝒜 (S₀.withT hT).h y ((S₀.withT hT).M.fibre ζ) v = (w.1, tanMap E (emC T.i.X.L) (T.i.X.B.u y) w.2) := by
  have i1 : IsEmpty (Fin T.i.X.B.top) := (S₀.withT hT).top
  have i2 : IsEmpty (FloorNode T.i.X.B) := (S₀.withT hT).node
  have i3 : IsEmpty (IfacePair T.i.X.B) := (S₀.withT hT).iface
  refine Exists.elim (CentreSetup.IsUnitAt.value (S := S₀.withT hT) (T₀ := T) (S₀.isUnitAt_withT hT) ζ hy v) fun w e => ⟨w, e.1, ?_⟩
  have e4 := ChartData.evM_move (X := T.i.X) (𝒜 := (S₀.withT hT).𝒜) (h := (S₀.withT hT).h) (T.i.X.isoAt_refl y) (T.i.X.D_isoAt_refl y v) e.2
  exact (congrArg (fun ζ' => evM (S₀.withT hT).𝒜 (S₀.withT hT).h y ((S₀.withT hT).M.fibre ζ') v) ((T.centrePt T.mem hy₀).transferK_self_apply ζ)).symm.trans e4

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
/-- **The forms of two vectors `ζ`, `ζ'` at `x` and `x_k`, where `ζ'` is the restriction of `ζ`.** -/
theorem evM_of_res (ζ : ↥(F.T.centrePt F.T.mem hys).K) (ζ' : ↥((F.Tb k).centrePt (F.Tb k).mem (hyb k)).K) (hζ : (show (F.Xb k).Fm 0 from ζ'.1) = F.resb k 0 (show F.X.Fm 0 from ζ.1)) {y : (F.Xb k).Srf.S} (hy : y ∉ (endSystem δ (F.Xb k).hB).pts) (v : E2) :
    evM (S'.withT hT').𝒜 (S'.withT hT').h y ((S'.withT hT').M.fibre ζ') v = evM (S.withT hT).𝒜 (S.withT hT).h (F.e k y) ((S.withT hT).M.fibre ζ) (tm (F.Xb k).Srf F.X.Srf (F.e k) y v) := by
  have i1 : IsEmpty (FloorNode F.B) := (S.withT hT).node
  have hu : (F.Xb k).B.u y = F.X.B.u (F.e k y) := (F.𝔮 k).hR.u y
  refine Exists.elim (S.value_withT hT ζ (y := F.e k y) (F.notMem_pts k hy) (tm (F.Xb k).Srf F.X.Srf (F.e k) y v)) fun w e => Exists.elim (S'.value_withT hT' ζ' (y := y) hy v) fun w' e' => ?_
  have h1 := DFunLike.congr_fun ((F.𝔮 k).hR.ev_resF (F.hC k) F.hB 0 (show F.X.Fm 0 from ζ.1) y) v
  have h2 := (congrArg (fun η => evF 0 y η v) hζ).trans h1
  have h3 : embC F.X.L.emb J.Jtilde (F.X.B.u (F.e k y)) w' = embC F.X.L.emb J.Jtilde (F.X.B.u (F.e k y)) w := (congrArg (fun q => embC F.X.L.emb J.Jtilde q w') hu).symm.trans (e'.1.symm.trans (h2.trans e.1))
  have h4 : w' = w := embC_injective F.K.proper J.Jtilde _ h3
  subst h4
  exact e'.2.trans ((congrArg (fun q => ((w'.1, tanMap E (emC F.X.L) q w'.2) : ℝ × (Fin F.X.N → ℝ))) hu).trans e.2.symm)

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
/-- **The form of the restriction of a vector `ζ` of the fibre to the part `k` is the restriction of the form of `ζ`**: `η'(y)v = η(e y)(Te · v)`. -/
theorem evM_res (ζ : ↥((partGerm G ha hF).point hys).K) {y : (F.Xb k).Srf.S} (hy : y ∉ (endSystem δ (F.Xb k).hB).pts) (v : E2) :
    evM (S'.withT hT').𝒜 (S'.withT hT').h y ((S'.withT hT').M.fibre (((partGerm G ha hF).pointb hyb k).transferK ((F.Tb k).centrePt (F.Tb k).mem (hyb k)) ((partGerm G ha hF).res hys hyb k ζ))) v =
      evM (S.withT hT).𝒜 (S.withT hT).h (F.e k y) ((S.withT hT).M.fibre (((partGerm G ha hF).point hys).transferK (F.T.centrePt F.T.mem hys) ζ)) (tm (F.Xb k).Srf F.X.Srf (F.e k) y v) :=
  evM_of_res S hT k S' hT' _ _ (res_eq G ha hF k ζ) hy v

end Germ

end UnionSetup

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["isRestrVar_dg", "exists_coords", "exists_unip_lam", "val_transferK_res", "res_eq", "value_withT", "evM_of_res", "evM_res"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
