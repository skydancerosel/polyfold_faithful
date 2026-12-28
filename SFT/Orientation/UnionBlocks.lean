import SFT.Orientation.UnionSplitPart
import SFT.Orientation.CentreFloorIso

/-!
# The block form of the operators of a union

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 17, §18.3–18.4.

The building `B` has one floor and no nodes, and `j : C → B` is the inclusion of a part. The tangent space and the fibre at `B` are the products of those at `C` and of a space which belongs to the other components, and the linearization at `B` is, for the first factor, the one at `C`.

* **`CentreSetup.IsBlockForm`**: the block form, for the surface of the building read by any isomorphism; it exists (`CentreSetup.exists_isBlockForm`).
* **`CentreSetup.exists_blockForm_agree`**: this statement for the choices at the centres of two charts, with the orientations and the sign of the change of the order of the punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

theorem compatOn_refl {X : NodedSurface} (W : EndSystem X) : CompatOn (NodedSurface.Iso.refl X) W W := ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => rfl⟩

section General

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)}
  {X₀ : NodedSurface} {W₀ : EndSystem X₀} (𝒜 : Ambient J Φ) {u₀ : X₀.S → Q} (e : X₀.Iso S.T.i.X.Srf) [Fintype W₀.Γ] [DecidableEq W₀.Γ]
  {a₀ : X₀.S → ℝ} (h₀ : W₀.IsSmoothCylMap J.Jtilde a₀ u₀)
  {x' : R.S.A.X.PObj.Level 1} {hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet} (S' : CentreSetup R 𝔉 bp hys') {p' : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x')}
  {𝒰 : W₀.Partition Bool} [∀ i, Fintype (𝒰.sys i).Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] (e' : (𝒰.surf true).Iso S'.T.i.X.Srf)


variable {S 𝒜 e h₀ S'} in
/-- **The block form of the operators at a building and at a part.** `A` and `Γ` are the coordinates of the tangent space and of the fibre at the building on the two parts, `a₁` and `g₁` those of the tangent space and of the fibre at the part; `Rel` relates the tangent vectors at the building to those at the part. -/
def CentreSetup.IsBlockForm (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F) {T' : ↥p'.T →L[ℝ] ↥p'.K} (hT' : T' ∈ p'.linSet R.F)
    {D₀ : PunctChoice W₀ J a₀ u₀} (U : UnionData 𝒜 h₀ D₀ 𝒰 (e.φ ⁻¹' S.T.i.X.B.special)) (hW : W₀.pts ⊆ e.φ ⁻¹' S.T.i.X.B.special) (Rel : ↥p.T → ↥p'.T → Prop) {𝒪 : OrbitData W₀ J a₀ u₀} (hU : 𝒪.Uses 𝔉 0) (l₀ : List W₀.Γ) (lA : List (𝒰.sys true).Γ)
    {lB : List (𝒰.sys false).Γ} (hB : lB.Nodup) (hB' : ∀ x, x ∈ lB) (A : ↥p.T ≃L[ℝ] U.LT × U.X₁) (Γ : ↥p.K ≃L[ℝ] ((mapBundle 𝒜 (𝒰.restr_map h₀ true)).sp 2 (le_refl 2)) 0 × ((mapBundle 𝒜 (𝒰.restr_map h₀ false)).sp 2 (le_refl 2)) 0) (a₁ : ↥p'.T ≃L[ℝ] U.LT) (g₁ : ↥p'.K ≃L[ℝ] ((mapBundle 𝒜 (𝒰.restr_map h₀ true)).sp 2 (le_refl 2)) 0) : Prop :=
  Orientation.IsSplit (ptOpr hF.2 p hT) (readOr hF.2 hys (S.or hd hF hsec) hT) (ptOpr hF.2 p' hT') (readOr hF.2 hys' (S'.or hd hF hsec) hT') (U.splitT 𝒪 hW).op (U.opF 𝒪 hW)
        (partOr (𝒪 := 𝒪) 𝒜 h₀ D₀ (le_refl 2) 0 𝒰 U.p U.𝒱 U.κ U.hκ (U.pts_subset hW) U.𝒦 U.ht U.c₁ (mapOr 𝒜 (𝒰.restr_map h₀ false) (le_refl 2) (hU.part false) hB hB')) A Γ a₁ g₁
        (Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ (lA.map (Partition.IsSplit.pt 𝒰 true) ++ lB.map (Partition.IsSplit.pt 𝒰 false))).val ∧
  (∀ t t', Rel t t' → a₁ t' = (A t).1) ∧
  (∀ t : ↥p.T, ∃ φ A', S.Reads W₀ 𝒜 u₀ e t φ A') ∧
  (∀ (t : ↥p.T) φ A', S.Reads W₀ 𝒜 u₀ e t φ A' → ∃ r, ∀ i, VarRel Φ (𝒰.sys i).pts (fun y => a₀ (𝒰.val i y)) (fun y => u₀ (𝒰.val i y)) (𝒰.val i ⁻¹' (e.φ ⁻¹' S.T.i.X.B.special)) (U.vals i (U.qP 𝒪 hW (A t) i)) ((U.part i).A (U.qP 𝒪 hW (A t) i).1) (fun y => φ (𝒰.val i y)) ((𝒰.emb U.p i).pullΩ A') r) ∧
  ∀ k, S.IsReadK 𝒜 h₀ e p k ((isSplit_map 𝒜 h₀ 𝒰).formU (le_refl 2) 0 (Γ k))

variable {S 𝒜 e h₀ S' e'}
variable (hc : CompatOn e W₀ (endSystem δ S.T.i.X.hB)) {r : X₀.S → ℝ} (hlc : IsLocallyConstant r) (hx : ∀ z ∉ W₀.pts, a₀ z = S.T.i.X.B.a (e.φ z) + r z) (hu : ∀ z ∉ W₀.pts, u₀ z = S.T.i.X.B.u (e.φ z))
  (hc' : CompatOn e' (𝒰.sys true) (endSystem δ S'.T.i.X.hB)) {r' : (𝒰.surf true).S → ℝ} (hlc' : IsLocallyConstant r') (hx' : ∀ z ∉ (𝒰.sys true).pts, a₀ (𝒰.val true z) = S'.T.i.X.B.a (e'.φ z) + r' z) (hu' : ∀ z ∉ (𝒰.sys true).pts, u₀ (𝒰.val true z) = S'.T.i.X.B.u (e'.φ z))

set_option maxHeartbeats 4000000 in
/-- **The block form exists.** -/
theorem CentreSetup.exists_isBlockForm (hcy : ∀ z, ¬ S.T.i.X.B.IsTrivialCyl z) (hcy' : ∀ z, ¬ S'.T.i.X.B.IsTrivialCyl z) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F) {T' : ↥p'.T →L[ℝ] ↥p'.K} (hT' : T' ∈ p'.linSet R.F)
    {D₀ : PunctChoice W₀ J a₀ u₀} (U : UnionData 𝒜 h₀ D₀ 𝒰 (e.φ ⁻¹' S.T.i.X.B.special)) (hW : W₀.pts ⊆ e.φ ⁻¹' S.T.i.X.B.special) (hsp : e'.φ ⁻¹' S'.T.i.X.B.special = 𝒰.val true ⁻¹' (e.φ ⁻¹' S.T.i.X.B.special))
    {Rel : ↥p.T → ↥p'.T → Prop} (hR : CentreSetup.PartRel S 𝒜 e h₀ S' 𝒰 e' U.p T T' Rel)
    {𝒪 : OrbitData W₀ J a₀ u₀} (hU : 𝒪.Uses 𝔉 0) {l₀ : List W₀.Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀) (e₁ : S.l = l₀.map (along_map hc 𝒜 hlc hx hu h₀ S.h).pt) (hϑ : ∀ x, Angle (𝒪.φ x) (e.chart (S.𝒪.φ ((along_map hc 𝒜 hlc hx hu h₀ S.h).pt x))) 0)
    {lA : List (𝒰.sys true).Γ} (hA : lA.Nodup) (hA' : ∀ x, x ∈ lA) (e₁' : S'.l = lA.map (along_map hc' 𝒜 hlc' hx' hu' (𝒰.restr_map h₀ true) S'.h).pt) (hϑ' : ∀ x, Angle ((𝒰.orbits 𝒪 true).φ x) (e'.chart (S'.𝒪.φ ((along_map hc' 𝒜 hlc' hx' hu' (𝒰.restr_map h₀ true) S'.h).pt x))) 0)
    {lB : List (𝒰.sys false).Γ} (hB : lB.Nodup) (hB' : ∀ x, x ∈ lB) (hp : (lA.map (Partition.IsSplit.pt 𝒰 true) ++ lB.map (Partition.IsSplit.pt 𝒰 false)).Perm l₀) :
    ∃ A Γ a₁ g₁, CentreSetup.IsBlockForm (S := S) (S' := S') hd hF hsec hT hT' U hW Rel hU l₀ lA hB hB' A Γ a₁ g₁ :=
  Exists.elim (CentreSetup.exists_isSplit hc hlc hx hu hc' hlc' hx' hu' hcy hcy' hd hF hsec hT hT' U hW hsp hR hU hl hl' e₁ hϑ hA hA' e₁' hϑ' hB hB' hp) fun A B => Exists.elim B fun Γ B => Exists.elim B fun a₁ B => Exists.elim B fun g₁ B =>
    ⟨A, Γ, a₁, g₁, B⟩

end General

section Centre

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)} {x' : R.S.A.X.PObj.Level 1} {hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet} (S' : CentreSetup R 𝔉 bp hys') {p' : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x')}
  (𝒜 : Ambient J Φ)

/-- The choices for the division of the floor exist at the centre of a chart. -/
theorem CentreSetup.nonempty_unionData (hcy : ∀ z, ¬ S.T.i.X.B.IsTrivialCyl z) (𝒰 : (endSystem δ S.T.i.X.hB).Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] (pt : ∀ i, (𝒰.surf i).S) : Nonempty (UnionData 𝒜 S.h S.D₀ 𝒰 ((NodedSurface.Iso.refl S.T.i.X.Srf).φ ⁻¹' S.T.i.X.B.special)) :=
  UnionData.exists S.𝒪.hasOrbitEnds pt S.T.i.X.hB.finite_special S.T.i.X.pts_subset_specialPts (𝓁 := S.curveLev (compatOn_refl _) Unit) (eq_empty_of_forall_notMem fun _ hz => hcy _ hz) (S.curveCon 𝒜 (compatOn_refl _) Unit)
    ((congrArg (holFields S.T.i.X.Srf.j) (S.curveZ_eq 𝒜 (compatOn_refl _) Unit)).symm.trans S.holFields_curveZ)
    (S.curveCon_isTransversal 𝒜 (compatOn_refl _) (IsLocallyConstant.const (0 : ℝ)) (fun _ _ => (add_zero _).symm) (fun _ _ => rfl) Unit)

variable {S S'} {j : S'.T.i.X.Srf.S → S.T.i.X.Srf.S} (h : BuildingData.Agree j S'.T.i.X.B S.T.i.X.B 0) {𝒰 : (endSystem δ S.T.i.X.hB).Partition Bool} {τ : (𝒰.surf true).Iso S'.T.i.X.Srf} (hτ : ∀ z, j (τ.φ z) = 𝒰.val true z)
include h hτ

set_option maxHeartbeats 1000000 in
/-- **The markers of the part**: the markers of the union correspond to those of `C`. -/
theorem CentreSetup.ray_part (hcτ : CompatOn τ (𝒰.sys true) (endSystem δ S'.T.i.X.hB))
    (hray : ∀ y ∈ S'.T.i.X.B.punct, ∃ r : ℝ, 0 < r ∧ S.d.ray (j y) = r • tm S'.T.i.X.Srf S.T.i.X.Srf j y (S'.d.ray y)) :
    ∀ y ∈ (𝒰.sys true).Γ, ∃ s : ℝ, 0 < s ∧ S'.d.ray (τ.φ y) = s • τ.D y (S.d.ray (𝒰.val true y)) := fun y hy => by
  have h1 : ∀ z t, tm S'.T.i.X.Srf S.T.i.X.Srf j (τ.φ z) (τ.D z t) = t := fun z t =>
    (h.emb.tm_comp (isEmb_iso τ) z t).symm.trans ((congrArg (fun φ : (𝒰.surf true).S → S.T.i.X.Srf.S => tm (𝒰.surf true) S.T.i.X.Srf φ z t) (funext hτ)).trans (tm_pval _ _))
  obtain ⟨r, hr, e⟩ := hray (τ.φ y) ((hcτ.Γ y).1 hy)
  refine ⟨r⁻¹, inv_pos.2 hr, h.emb.tm_injective (τ.φ y) ?_⟩
  rw [map_smul, h1 y, ← hτ y, e, inv_smul_smul₀ hr.ne']

set_option maxHeartbeats 4000000 in
/-- **The block form of the operators at a building and at a part `j : C → B`.** `A` and `Γ` are the coordinates of the tangent space and of the fibre at the building on the part and on the other components. -/
theorem CentreSetup.exists_blockForm_agree [∀ i, Fintype (𝒰.sys i).Γ] [∀ i, DecidableEq (𝒰.sys i).Γ]
    (hcy : ∀ z, ¬ S.T.i.X.B.IsTrivialCyl z) (hcy' : ∀ z, ¬ S'.T.i.X.B.IsTrivialCyl z) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F) {T' : ↥p'.T →L[ℝ] ↥p'.K} (hT' : T' ∈ p'.linSet R.F)
    (hcτ : CompatOn τ (𝒰.sys true) (endSystem δ S'.T.i.X.hB)) (pt : ∀ i, (𝒰.surf i).S)
    {Rel : ↥p.T → ↥p'.T → Prop} (hR : ∀ pt, CentreSetup.PartRel S 𝒜 (NodedSurface.Iso.refl S.T.i.X.Srf) S.h S' 𝒰 τ pt T T' Rel)
    (hray : ∀ y ∈ S'.T.i.X.B.punct, ∃ r : ℝ, 0 < r ∧ S.d.ray (j y) = r • tm S'.T.i.X.Srf S.T.i.X.Srf j y (S'.d.ray y))
    {lA : List (𝒰.sys true).Γ} (hA : lA.Nodup) (hA' : ∀ x, x ∈ lA) (eA : S'.l.map (fun x => x.1) = lA.map fun x => τ.φ x.1)
    {lB : List (𝒰.sys false).Γ} (hB : lB.Nodup) (hB' : ∀ x, x ∈ lB) (hp : (lA.map (Partition.IsSplit.pt 𝒰 true) ++ lB.map (Partition.IsSplit.pt 𝒰 false)).Perm S.l) :
    ∃ (U : UnionData 𝒜 S.h S.D₀ 𝒰 ((NodedSurface.Iso.refl S.T.i.X.Srf).φ ⁻¹' S.T.i.X.B.special)) (hW : (endSystem δ S.T.i.X.hB).pts ⊆ (NodedSurface.Iso.refl S.T.i.X.Srf).φ ⁻¹' S.T.i.X.B.special) (A : _) (Γ : _) (a₁ : _) (g₁ : _),
      CentreSetup.IsBlockForm (S := S) (S' := S') (e := NodedSurface.Iso.refl S.T.i.X.Srf) (h₀ := S.h) (𝒰 := 𝒰) hd hF hsec hT hT' U hW Rel S.uses S.l lA hB hB' A Γ a₁ g₁ := by
  refine Exists.elim (exists_true_iff_nonempty.2 (S.nonempty_unionData 𝒜 hcy 𝒰 pt)) fun U _ => ⟨U, S.T.i.X.pts_subset_specialPts, ?_⟩
  exact CentreSetup.exists_isBlockForm (S := S) (S' := S') (𝒜 := 𝒜) (e := NodedSurface.Iso.refl S.T.i.X.Srf) (h₀ := S.h) (𝒰 := 𝒰) (e' := τ) (compatOn_refl _) (r := fun _ => 0) (IsLocallyConstant.const (0 : ℝ)) (fun _ _ => (add_zero _).symm) (fun _ _ => rfl)
    hcτ (r' := fun _ => 0) (IsLocallyConstant.const (0 : ℝ)) (fun z _ => ((congrArg S.T.i.X.B.a (hτ z)).symm.trans (h.a _).symm).trans (add_zero _).symm) (fun z _ => (congrArg S.T.i.X.B.u (hτ z)).symm.trans (h.u _).symm) hcy hcy' hd hF hsec hT hT' U S.T.i.X.pts_subset_specialPts (Set.ext fun z => (h.special S.T.i.X.hB.floor_node (τ.φ z)).symm.trans (iff_of_eq (congrArg (· ∈ S.T.i.X.B.special) (hτ z)))) (hR U.p) S.uses S.nodup S.all
    (order_eq (c := fun _ => (0 : ℝ)) (compatOn_refl _) 𝒜 (IsLocallyConstant.const (0 : ℝ)) (fun _ _ => (add_zero _).symm) (fun _ _ => rfl) S.h S.h rfl) (angle_of_marked (c := fun _ => (0 : ℝ)) (compatOn_refl _) 𝒜 (IsLocallyConstant.const (0 : ℝ)) (fun _ _ => (add_zero _).symm) (fun _ _ => rfl) S.h S.h S.marked S.marked fun y _ => ⟨1, one_pos, by rw [one_smul, NodedSurface.Iso.D_refl]; rfl⟩)
    hA hA' (order_eq (c := fun _ => (0 : ℝ)) hcτ 𝒜 (IsLocallyConstant.const (0 : ℝ)) (fun z _ => ((congrArg S.T.i.X.B.a (hτ z)).symm.trans (h.a _).symm).trans (add_zero _).symm) (fun z _ => (congrArg S.T.i.X.B.u (hτ z)).symm.trans (h.u _).symm) (𝒰.restr_map S.h true) S'.h eA) (angle_of_marked (c := fun _ => (0 : ℝ)) hcτ 𝒜 (IsLocallyConstant.const (0 : ℝ)) (fun z _ => ((congrArg S.T.i.X.B.a (hτ z)).symm.trans (h.a _).symm).trans (add_zero _).symm) (fun z _ => (congrArg S.T.i.X.B.u (hτ z)).symm.trans (h.u _).symm) (𝒰.restr_map S.h true) S'.h (S.marked.part _ true) S'.marked (CentreSetup.ray_part h hτ hcτ hray)) hB hB' hp

end Centre

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["IsBlockForm", "exists_isBlockForm", "exists_blockForm_agree", "ray_part", "nonempty_unionData"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
