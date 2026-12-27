import SFT.Orientation.CentreMor
import SFT.Orientation.CentreOr

/-!
# The orientation at an object under a change of the decoration

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11.1; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The orientation `CentreSetup.or` is computed in a chart centred at an object `x`, for an order of the punctures and for asymptotic markers. Here the chart remains the same and the decoration changes.

* `OrSgn ε r r'`: the orientations `r`, `r'` of `DET (f, x)` differ at all operators by the sign `(-1)^ε`;
* `ChartParam.toOrx_sgZ`: the signs pass through the parametrization;
* `CentreSetup.withEnds`: the same chart with other data at the punctures;
* **`CentreSetup.or_withEnds`**: the sign is the Koszul sign of the change of the order, times `(-1)^{j_x}` for each bad orbit at which the marker is rotated by `j_x / κ_x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

/-! ## 1. Signs of orientations of the section -/

section Sign

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P} [ParacompactSpace (pullbackSpace P X.src)] {f : Obj → W} {x : Obj}

/-- **The orientations `r` and `r'` differ by the sign `(-1)^ε`** at all operators of `Lin(f, x)`. -/
def OrSgn {q : ChartPoint B x} {hf : B.IsScFredholmSection f} (ε : ZMod 2) (r r' : q.Or f hf) : Prop :=
  ∀ (L : ↥q.T →L[ℝ] ↥q.K) (hL : L ∈ q.linSet f), r' ⟨L, hL⟩ = sgZ (T := ⟨L, q.isFredholm_of_mem_linSet hf L hL⟩) ε (r ⟨L, hL⟩)

theorem OrSgn.eq {q : ChartPoint B x} {hf : B.IsScFredholmSection f} {r r' : q.Or f hf} (h : OrSgn 0 r r') : r' = r :=
  Subtype.ext (funext fun L => (h L.1 L.2).trans (sgZ_zero (T := ⟨L.1, q.isFredholm_of_mem_linSet hf L.1 L.2⟩) _))

/-- The transfer to another chart point preserves the signs. -/
theorem OrSgn.transfer {p q : ChartPoint B x} {hf : B.IsScFredholmSection f} (hx : x ∈ X.PObj.smoothSet) {ε : ZMod 2} {r r' : p.Or f hf} (h : OrSgn ε r r') (s s' : q.Or f hf) (hs : s = p.orTransfer q hf hx r) (hs' : s' = p.orTransfer q hf hx r') : OrSgn ε s s' := by
  intro L₁ h₁
  have hL := p.transfer_mem_linSet q hf hx L₁ h₁
  have e : ∀ v, L₁ (p.transferT q v) = p.transferK q ((((p.transferK q).symm : ↥q.K →L[ℝ] ↥p.K) ∘L L₁ ∘L (p.transferT q : ↥p.T →L[ℝ] ↥q.T)) v) := fun v => ((p.transferK q).apply_symm_apply _).symm
  have k := conj_value hf _ _ (p.transfer_mem_linSet q hf hx) r s hs hL h₁ e
  have k' := conj_value hf _ _ (p.transfer_mem_linSet q hf hx) r' s' hs' hL h₁ e
  rw [k, k', h _ hL]
  exact conjOr_sgn _ _ e _ _

variable {p : ChartPoint B x} {G F' : ScBanach} {C : Set (G 0)} [CompleteSpace (G 0)] (M : ChartParam p G F' C) {T : FredholmOp (G 0) (F' 0)}

theorem ChartParam.readOr_symm_sgZ (hf : B.IsScFredholmSection f) {L₀ : ↥p.T →L[ℝ] ↥p.K} (h₀ : L₀ ∈ p.linSet f) (h : IsCompactOperator (T.1 - M.lin f)) (ε : ZMod 2) (o : Orientation.Or T) :
    OrSgn ε ((M.readOr hf h₀ h).symm o) ((M.readOr hf h₀ h).symm (sgZ ε o)) := by
  intro L hL
  have hv : ∀ o', glue (M.near hf hL h) ((M.readOr hf h₀ h).symm o' ⟨L, hL⟩) = o' := fun o' => (M.readOr_apply hf h₀ hL h _).symm.trans ((M.readOr hf h₀ h).apply_symm_apply o')
  refine glue_injective (M.near hf hL h) ((hv _).trans ?_)
  exact ((glue_sgn (M.near hf hL h) _ _).trans (congrArg (sgn _) (hv o))).symm

/-- **The signs pass through the parametrization.** -/
theorem ChartParam.toOrx_sgZ (hf : B.IsScFredholmSection f) (hx : x ∈ X.PObj.smoothSet) (hs : B.HasScPlusSectionsThrough) (h : IsCompactOperator (T.1 - M.lin f)) (ε : ZMod 2) (o : Orientation.Or T) :
    OrSgn (q := orPt B x hx) (hf := hf) ε (M.toOrx hf hx hs h o) (M.toOrx hf hx hs h (sgZ ε o)) :=
  OrSgn.transfer hx (M.readOr_symm_sgZ hf (p.linSet_nonempty hf hx hs).choose_spec h ε o) _ _ rfl rfl

end Sign

/-! ## 2. The same chart with other data at the punctures -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet}

open Classical in
/-- **The orientation of the operator in a chart, for other data at the punctures.** -/
theorem ChartData.chartOr_ends {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
    {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁) (hD : CutVanishes D₀ X.condPts) {𝒪 𝒪' : OrbitData (endSystem δ X.hB) J X.B.a X.B.u}
    (hU : 𝒪.Uses 𝔉 0) (hU' : 𝒪'.Uses 𝔉 0) {l l' : List (endSystem δ X.hB).Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l) (hn : l'.Nodup) (hn' : ∀ x, x ∈ l') (hp : l.Perm l') (j : (endSystem δ X.hB).Γ → ℕ) (hϑ : ∀ x, Angle (𝒪'.φ x) (𝒪.φ x) (j x * ((𝒪'.P x).k : ℝ)⁻¹)) :
    chartOr c hD hU' hn hn' = sgZ ((∑ x, (j x : ZMod 2) * if IsBad H (𝒪'.P x) then 1 else 0) + Weyl.koszulExp (ptPr 𝒪 𝔉) l l') (chartOr c hD hU hl hl') := by
  have h1 := mapOr_perm 𝒜 h (le_refl 2) hU hl hl' hp
  have h2 := mapOr_chart (𝒜 := 𝒜) (h := h) (hℓ := le_refl 2) hn hn' hU' hU j hϑ
  rw [koszulExp_reverse _ hp hl] at h1
  set A : ZMod 2 := ∑ x, (j x : ZMod 2) * if IsBad H (𝒪'.P x) then 1 else 0
  have h3 : mapOr 𝒜 h (le_refl 2) hU' hn hn' = sgZ (A + Weyl.koszulExp (ptPr 𝒪 𝔉) l l') (mapOr 𝒜 h (le_refl 2) hU hl hl') := by
    have h4 := congrArg (sgZ A) h2
    rw [sgZ_sgZ, CharTwo.add_self_eq_zero, sgZ_zero] at h4
    exact h4.symm.trans ((congrArg (sgZ A) h1).trans (sgZ_sgZ _ _ _))
  have h5 : floorSurfOr 𝒜 h D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked (X.pointCon_isTransversal 𝒜 h) c (oneFloorOr X.B.top) hU' hn hn' =
      sgZ (A + Weyl.koszulExp (ptPr 𝒪 𝔉) l l') (floorSurfOr 𝒜 h D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked (X.pointCon_isTransversal 𝒜 h) c (oneFloorOr X.B.top) hU hl hl') := by
    rw [floorSurfOr, h3]
    exact floorSecOr_sgZ 𝒜 h D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked (X.pointCon_isTransversal 𝒜 h) c (oneFloorOr X.B.top) 𝒪.hasOrbitEnds _ _
  rw [chartOr, h5]
  exact conjOr_sgn _ _ _ _ _

namespace CentreSetup

variable (S : CentreSetup a 𝔉 bp hx) (e : NumDeco bp (bld S.T.i.X.hB)) {𝒪 : OrbitData (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u} (hU : 𝒪.Uses 𝔉 0) (hm : 𝒪.Marked e.ray) {l : List (endSystem δ S.T.i.X.hB).Γ} (ho : IsEndOrder e.toDeco l) (hn : l.Nodup) (ha' : ∀ x, x ∈ l)

/-- **The same chart** with the decoration `e` and adapted data at the punctures. -/
def withEnds : CentreSetup a 𝔉 bp hx := { S with d := e, 𝒪 := 𝒪, uses := hU, marked := hm, l := l, order := ho, nodup := hn, all := ha' }

theorem withEnds_deco : (S.withEnds e hU hm ho hn ha').deco = (ModelDeco.inTriv S.T S.T.mem).symm (transport bp (S.T.pt x).2 e.cls) := rfl

theorem or_withEnds_eq (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) :
    (S.withEnds e hU hm ho hn ha').or hd hF hsec = S.M.toOrx (T := S.op) hF.2 hx hsec (S.isCompactOperator_op hd hF) (chartOr S.c S.cut hU hn ha') := by
  delta CentreSetup.or CentreSetup.opOr CentreSetup.op withEnds; dsimp only

open Classical in
/-- **The orientation at `x` for another decoration of the building**: the Koszul sign of the change of the order, and `(-1)^{j_x}` for each bad orbit at which the marker is rotated by `j_x / κ_x`. -/
theorem or_withEnds (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (hp : S.l.Perm l) (j : (endSystem δ S.T.i.X.hB).Γ → ℕ) (hϑ : ∀ x, Angle (𝒪.φ x) (S.𝒪.φ x) (j x * ((𝒪.P x).k : ℝ)⁻¹)) :
    OrSgn (q := orPt a.S.A.B x hx) (hf := hF.2) ((∑ x, (j x : ZMod 2) * if IsBad H (𝒪.P x) then 1 else 0) + Weyl.koszulExp (ptPr S.𝒪 𝔉) S.l l) (S.or hd hF hsec) ((S.withEnds e hU hm ho hn ha').or hd hF hsec) := by
  rw [S.or_withEnds_eq e hU hm ho hn ha', chartOr_ends S.c S.cut S.uses hU S.nodup S.all hn ha' hp j hϑ]
  exact S.M.toOrx_sgZ hF.2 hx hsec (S.isCompactOperator_op hd hF) _ S.opOr

end CentreSetup

end SFT
