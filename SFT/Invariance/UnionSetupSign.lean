import SFT.Orientation.UnionFour
import SFT.Orientation.UnionCentres
import SFT.Orientation.UnionPairs
import SFT.Orientation.UnionBlockSigns
import SFT.Orientation.NeckReadLetters
import SFT.Orientation.JoinWords
import SFT.Orientation.DecoSign
import SFT.Invariance.UnionNodeInjective
import SFT.Invariance.UnionAtSetup
import SFT.Invariance.HomologyInvariance

/-!
# The sign of a union with a common part

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), Section 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory* (Math. Z. 2004), for the orientation of a disconnected curve.

A building `α` with one floor and without trivial cylinders is the union of two parts `W₁`, `W₂`, and the common part `W₁ ∩ W₂` has no punctures. The orientations are those which are defined by the limit at infinity (`limDeco`).

* `CentreSetup.restr_onto`: every tangent vector at a part is a restriction of a tangent vector at the building, and the restriction of `0` is `0`.
* `UnionSetup.fourBlocks`: the four operators at the centre of compatible charts have block forms with the same second factor.
* **`isBlockUnionSetup_limDeco`**: the sign at `α` is the product of the signs at `W₁`, `W₂`, `W₁ ∩ W₂` and of the sign `faceSign` of the empty matching, for every system of compatible charts. Nodes are allowed.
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
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Restrictions to a part -/

section Restr

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys) {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)}
  {x₀ : R.S.A.X.PObj.Level 1} {hy₀ : R.S.A.X.PObj.levelVal 1 x₀ ∈ R.S.A.X.PObj.smoothSet} (S₀ : CentreSetup R 𝔉 bp hy₀) {p₀ : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x₀)}
  {e₀ : S₀.T.i.X.Srf.S → S.T.i.X.Srf.S} {h : BuildingData.Agree e₀ S₀.T.i.X.B S.T.i.X.B 0} {h0 : S.T.i.X.B.top = 0} {τ : ((h.parts h0 S.T.i.X.hB).surf true).Iso S₀.T.i.X.Srf}

set_option maxHeartbeats 4000000 in
-- the types of the choices are large
/-- **Restrictions to a part**: every tangent vector at the part is a restriction, and the restriction of `0` is `0`. -/
theorem CentreSetup.restr_onto (hcy : ∀ z, ¬ S.T.i.X.B.IsTrivialCyl z) (hcy₀ : ∀ z, ¬ S₀.T.i.X.B.IsTrivialCyl z) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F) {T₀ : ↥p₀.T →L[ℝ] ↥p₀.K} (hT₀ : T₀ ∈ p₀.linSet R.F)
    (hτ : ∀ z, e₀ (τ.φ z) = (h.parts h0 S.T.i.X.hB).val true z) (hcτ : CompatOn τ ((h.parts h0 S.T.i.X.hB).sys true) (endSystem δ S₀.T.i.X.hB))
    {Rel₀ : ↥p.T → ↥p₀.T → Prop} (tot₀ : ∀ t, ∃ t', Rel₀ t t') (r₀ : ∀ t t', Rel₀ t t' → CentreSetup.IsRestrPair S S₀ e₀ h h0 τ t t' (T t) (T₀ t'))
    (ray₀ : ∀ y ∈ S₀.T.i.X.B.punct, ∃ r : ℝ, 0 < r ∧ S.d.ray (e₀ y) = r • tm S₀.T.i.X.Srf S.T.i.X.Srf e₀ y (S₀.d.ray y)) (hord : Surjective e₀ → S₀.l.map (fun x => e₀ x.1) = S.l.map fun x => x.1) :
    (∀ t', ∃ t, ∀ t'', Rel₀ t t'' → t'' = t') ∧ ∀ t', Rel₀ 0 t' → t' = 0 := by
  by_cases hs : Surjective e₀
  · refine Exists.elim (CentreSetup.exists_isSplit_onto (S := S) (S' := S₀) hs hτ hcy hcy₀ hd hF hsec hT hT₀ tot₀ r₀ ray₀ (hord hs)) fun A B => Exists.elim B fun Γ B => ⟨fun t' => ⟨A.symm (t', PUnit.unit), fun t'' ht => (B.2 _ _ ht).trans (congrArg Prod.fst (A.apply_symm_apply _))⟩, fun t' ht => (B.2 _ _ ht).trans (congrArg Prod.fst (map_zero A))⟩
  · let f₀ : ∀ i, Fintype ((h.parts h0 S.T.i.X.hB).sys i).Γ := fun i => (EndSystem.finite _).fintype
    refine Exists.elim (not_forall.1 hs) fun x hx => ?_
    refine Exists.elim (exists_pval (hU := (h.parts h0 S.T.i.X.hB).closed false) (y := x) hx) fun z _ => ?_
    refine S₀.T.i.X.nonempty_srf.elim fun y₀ => ?_
    refine Exists.elim (exists_list_iso (h.parts h0 S.T.i.X.hB) hcτ S₀.nodup S₀.all) fun lA hlA => ?_
    have B₀ := S.exists_blockForm_agree (S' := S₀) S.𝒜 h hτ hcy hcy₀ hd hF hsec hT hT₀ hcτ (fun i => match i with | true => τ.φ.symm y₀ | false => z) (fun pt => CentreSetup.partRel_of_agree S S₀ S.𝒜 hτ pt tot₀ r₀) ray₀ hlA.1 hlA.2.1 hlA.2.2 (lB := Finset.univ.toList) (Finset.nodup_toList _) (fun x => Finset.mem_toList.2 (Finset.mem_univ x)) (perm_parts (h.parts h0 S.T.i.X.hB) hlA.1 hlA.2.1 (Finset.nodup_toList _) (fun x => Finset.mem_toList.2 (Finset.mem_univ x)) S.nodup S.all)
    refine Exists.elim B₀ fun U B₀ => Exists.elim B₀ fun hW B₀ => Exists.elim B₀ fun A B₀ => Exists.elim B₀ fun Γ B₀ => Exists.elim B₀ fun a₀ B₀ => Exists.elim B₀ fun g₀ B₀ => ?_
    exact ⟨fun t' => ⟨A.symm (a₀ t', 0), fun t'' ht => a₀.injective ((B₀.2.1 _ _ ht).trans (congrArg Prod.fst (A.apply_symm_apply _)))⟩, fun t' ht => a₀.injective ((B₀.2.1 _ _ ht).trans ((congrArg Prod.fst (map_zero A)).trans (map_zero a₀).symm))⟩

end Restr

/-! ## 2. The parities -/

section Parity

attribute [local instance] ChartData.decEnds ChartData.finEnds

/-- **The parities of the punctures** are those of the orbits of the building. -/
theorem ChartData.ptPr_eq_czParity [CompactSpace Q] {X : ChartData δ} (hl : ∀ m, (bld X.hB).IsLevel δ m) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u) (y : (endSystem δ X.hB).Γ) :
    ptPr 𝒪 𝔉 y = Building.ptPar (czParity J) (bld X.hB) y.1 := by
  change 𝔉.orbPar (𝒪.at_ y) = opar (czParity J) (X.B.orbit y.1)
  rw [X.orbit_at hl 𝔉 𝒪 y, ← 𝔉.orbPar_eq]; rfl

end Parity

/-! ## 3. The four operators in compatible charts -/

namespace UnionSetup

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {x : R.S.A.X.PObj.Level 1} {F : UnionSetup R x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hs : IsSection R.S.A.P R.F)
  {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hyb : ∀ k, R.S.A.X.PObj.levelVal 1 (F.xb k) ∈ R.S.A.X.PObj.smoothSet}
  (S : CentreSetup R 𝔉 bp hys) (hT : S.T = F.T) (Sb : ∀ k, CentreSetup R 𝔉 bp (hyb k)) (hTb : ∀ k, (Sb k).T = F.Tb k)

set_option maxHeartbeats 1600000 in
-- the types of the choices are large
/-- The restriction to the part `k`, for an operator at the building and an operator at the part which correspond to each other. -/
theorem isRestrPair_of (k : Fin 3) {h : BuildingData.Agree (F.e k) (F.Xb k).B F.X.B 0} {h0 : F.X.B.top = 0} {τ : ((h.parts h0 F.X.hB).surf true).Iso (F.Xb k).Srf} (hτ : ∀ z, F.e k (τ.φ z) = (h.parts h0 F.X.hB).val true z) (hcτ : CompatOn τ ((h.parts h0 F.X.hB).sys true) (endSystem δ (F.Xb k).hB))
    {T : ↥((partGerm G hd hs).point hys).T →L[ℝ] ↥((partGerm G hd hs).point hys).K} {T' : ↥((partGerm G hd hs).pointb hyb k).T →L[ℝ] ↥((partGerm G hd hs).pointb hyb k).K} (hres : ∀ w, (partGerm G hd hs).res hys hyb k (T ((partGerm G hd hs).dg hys w)) = T' ((partGerm G hd hs).dgb hyb k w))
    (t : ↥((partGerm G hd hs).point hys).T) (t' : ↥((partGerm G hd hs).pointb hyb k).T) (ht : ∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb k w = t') : CentreSetup.IsRestrPair (S.withT hT) ((Sb k).withT (hTb k)) (F.e k) h h0 τ t t' (T t) (T' t') := Exists.elim ht fun w hw => by
  have := isRestrPair G hd hs S hT k (Sb k) (hTb k) hτ hcτ w (T ((partGerm G hd hs).dg hys w))
  kernel_rw h2 := this with (hres w)
  have e1 := hw.1
  have e2 := hw.2
  subst e1 e2
  exact h2

set_option maxHeartbeats 1600000 in
-- the types of the choices are large
include S hT in
/-- The restriction from the part `k₁` to a part `k₂` which lies in it. -/
theorem isRestrPair_parts_of (k₁ k₂ : Fin 3) {σ : (F.Xb k₂).Srf.S → (F.Xb k₁).Srf.S} (hσ : ∀ y, F.e k₁ (σ y) = F.e k₂ y) {h : BuildingData.Agree σ (F.Xb k₂).B (F.Xb k₁).B 0} {h0 : (F.Xb k₁).B.top = 0} {τ : ((h.parts h0 (F.Xb k₁).hB).surf true).Iso (F.Xb k₂).Srf} (hτ : ∀ z, σ (τ.φ z) = (h.parts h0 (F.Xb k₁).hB).val true z)
    (hcτ : CompatOn τ ((h.parts h0 (F.Xb k₁).hB).sys true) (endSystem δ (F.Xb k₂).hB))
    {T : ↥((partGerm G hd hs).point hys).T →L[ℝ] ↥((partGerm G hd hs).point hys).K} {T₁ : ↥((partGerm G hd hs).pointb hyb k₁).T →L[ℝ] ↥((partGerm G hd hs).pointb hyb k₁).K} {T₂ : ↥((partGerm G hd hs).pointb hyb k₂).T →L[ℝ] ↥((partGerm G hd hs).pointb hyb k₂).K}
    (h₁ : ∀ w, (partGerm G hd hs).res hys hyb k₁ (T ((partGerm G hd hs).dg hys w)) = T₁ ((partGerm G hd hs).dgb hyb k₁ w)) (h₂ : ∀ w, (partGerm G hd hs).res hys hyb k₂ (T ((partGerm G hd hs).dg hys w)) = T₂ ((partGerm G hd hs).dgb hyb k₂ w))
    (t : ↥((partGerm G hd hs).pointb hyb k₁).T) (t' : ↥((partGerm G hd hs).pointb hyb k₂).T) (ht : ∃ w, (partGerm G hd hs).dgb hyb k₁ w = t ∧ (partGerm G hd hs).dgb hyb k₂ w = t') : CentreSetup.IsRestrPair ((Sb k₁).withT (hTb k₁)) ((Sb k₂).withT (hTb k₂)) σ h h0 τ t t' (T₁ t) (T₂ t') := Exists.elim ht fun w hw => by
  have := isRestrPair_parts G hd hs S hT (Sb k₁) (hTb k₁) (Sb k₂) (hTb k₂) hσ hτ hcτ w (T ((partGerm G hd hs).dg hys w))
  kernel_rw h3 := this with (h₁ w)
  kernel_rw h4 := h3 with (h₂ w)
  have e1 := hw.1
  have e2 := hw.2
  subst e1 e2
  exact h4

set_option maxHeartbeats 4000000 in
-- the types of the choices are large
include S hT Sb hTb in
/-- **Every tangent vector at a part is the derivative of a variation of the building.** -/
theorem dgb_surjective (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hcy : ∀ z, ¬ F.B.IsTrivialCyl z) (k : Fin 3)
    (ray : ∀ y ∈ (F.Xb k).B.punct, ∃ r : ℝ, 0 < r ∧ (S.withT hT).d.ray (F.e k y) = r • tm (F.Xb k).Srf F.X.Srf (F.e k) y (((Sb k).withT (hTb k)).d.ray y))
    (hord : Surjective (F.e k) → ((Sb k).withT (hTb k)).l.map (fun y => F.e k y.1) = (S.withT hT).l.map fun y => (y.1 : F.X.Srf.S))
    {T : ↥((partGerm G hd hs).point hys).T →L[ℝ] ↥((partGerm G hd hs).point hys).K} (hS : T ∈ ((partGerm G hd hs).point hys).linSet R.F) {T' : ↥((partGerm G hd hs).pointb hyb k).T →L[ℝ] ↥((partGerm G hd hs).pointb hyb k).K} (hS' : T' ∈ ((partGerm G hd hs).pointb hyb k).linSet R.F)
    (hres : ∀ w, (partGerm G hd hs).res hys hyb k (T ((partGerm G hd hs).dg hys w)) = T' ((partGerm G hd hs).dgb hyb k w)) : Surjective ((partGerm G hd hs).dgb hyb k) := fun t' => by
  refine Exists.elim ((F.agree k).exists_partIso (J := J) (h0 := F.top) (hB := F.X.hB) (hC := (F.Xb k).hB)) fun τ hτ => ?_
  have hc : ∀ z, ¬ (F.Xb k).B.IsTrivialCyl z := fun z h1 => hcy _ (((F.agree k).isTrivialCyl_iff F.X.hB.floor_node z).1 h1)
  have H := CentreSetup.restr_onto (S.withT hT) ((Sb k).withT (hTb k)) (e₀ := F.e k) (h := F.agree k) (h0 := F.top) (τ := τ) hcy hc hd hF hsec hS hS' hτ.1 hτ.2 (Rel₀ := fun t t' => ∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb k w = t')
    (fun t => Exists.elim (dg_surjective G hd hs t) fun w hw => ⟨_, w, hw, rfl⟩) (isRestrPair_of G hd hs S hT Sb hTb k hτ.1 hτ.2 hres) ray hord
  exact Exists.elim (H.1 t') fun t ht => Exists.elim (dg_surjective G hd hs t) fun w hw => ⟨w, ht _ ⟨w, hw, rfl⟩⟩

set_option maxHeartbeats 4000000 in
-- the types of the choices are large
/-- **The four operators at the centre of compatible charts.** The parts `0` and `1` cover the building and the part `2` is their common part; it has no punctures. `l₁` is the order of the punctures of the part `0`, followed by that of the part `1`. -/
theorem fourBlocks (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hcy : ∀ z, ¬ F.B.IsTrivialCyl z) (hcov : range (F.e 0) ∪ range (F.e 1) = univ) (hint : range (F.e 0) ∩ range (F.e 1) = range (F.e 2))
    (ray : ∀ k, ∀ y ∈ (F.Xb k).B.punct, ∃ r : ℝ, 0 < r ∧ (S.withT hT).d.ray (F.e k y) = r • tm (F.Xb k).Srf F.X.Srf (F.e k) y (((Sb k).withT (hTb k)).d.ray y))
    (hl₂ : ((Sb 2).withT (hTb 2)).l = []) (hord : ∀ k k' : Fin 3, ((Sb k').withT (hTb k')).l = [] → (k = 0 ∧ k' = 1 ∨ k = 1 ∧ k' = 0) → ((Sb k).withT (hTb k)).l.map (fun y => F.e k y.1) = (S.withT hT).l.map fun y => (y.1 : F.X.Srf.S))
    {l₁ : List (endSystem δ F.X.hB).Γ} (hl₁ : l₁.map (fun y => (y.1 : F.X.Srf.S)) = ((Sb 0).withT (hTb 0)).l.map (fun y => F.e 0 y.1) ++ ((Sb 1).withT (hTb 1)).l.map fun y => F.e 1 y.1)
    {T : ↥((partGerm G hd hs).point hys).T →L[ℝ] ↥((partGerm G hd hs).point hys).K} (hS : T ∈ ((partGerm G hd hs).point hys).linSet R.F) {T' : ∀ k, ↥((partGerm G hd hs).pointb hyb k).T →L[ℝ] ↥((partGerm G hd hs).pointb hyb k).K} (hS' : ∀ k, T' k ∈ ((partGerm G hd hs).pointb hyb k).linSet R.F)
    (hres : ∀ k w, (partGerm G hd hs).res hys hyb k (T ((partGerm G hd hs).dg hys w)) = T' k ((partGerm G hd hs).dgb hyb k w)) :
    Orientation.FourBlocks (ptOpr hF.2 _ hS) (readOr hF.2 hys ((S.withT hT).or hd hF hsec) hS) (ptOpr hF.2 _ (hS' 0)) (readOr hF.2 (hyb 0) (((Sb 0).withT (hTb 0)).or hd hF hsec) (hS' 0)) (ptOpr hF.2 _ (hS' 1)) (readOr hF.2 (hyb 1) (((Sb 1).withT (hTb 1)).or hd hF hsec) (hS' 1))
      (ptOpr hF.2 _ (hS' 2)) (readOr hF.2 (hyb 2) (((Sb 2).withT (hTb 2)).or hd hF hsec) (hS' 2)) (fun t t' => ∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb 0 w = t') (fun t t' => ∃ w, (partGerm G hd hs).dgb hyb 1 w = t ∧ (partGerm G hd hs).dgb hyb 2 w = t')
      (Weyl.koszulExp (ptPr (S.withT hT).𝒪 𝔉) (S.withT hT).l l₁).val := by
  have hc : ∀ k z, ¬ (F.Xb k).B.IsTrivialCyl z := fun k z h1 => hcy _ (((F.agree k).isTrivialCyl_iff F.X.hB.floor_node z).1 h1)
  -- the common part has no punctures, and a part which is everything has all of them
  have hno : ∀ y, y ∉ (F.Xb 2).B.punct := fun y hy => List.not_mem_nil (hl₂ ▸ ((Sb 2).withT (hTb 2)).all ⟨y, hy⟩)
  have hempty : ∀ k k' : Fin 3, (k = 0 ∧ k' = 1 ∨ k = 1 ∧ k' = 0) → Surjective (F.e k) → ((Sb k').withT (hTb k')).l = [] := fun k k' hk h1 => by
    refine List.eq_nil_iff_forall_not_mem.2 fun y _ => ?_
    have h2 : F.e k' y.1 ∈ range (F.e 2) := hint ▸ (by
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨h1 _, mem_range_self _⟩, ⟨mem_range_self _, h1 _⟩])
    exact Exists.elim h2 fun z hz => hno z (((F.agree 2).punct z).1 (hz ▸ ((F.agree k').punct y.1).2 y.2))
  have onto : ∀ k : Fin 3, k = 0 ∨ k = 1 → Surjective ((partGerm G hd hs).dgb hyb k) := fun k hk => dgb_surjective G hd hs S hT Sb hTb hF hsec hcy k (ray k) (fun h1 => by
    rcases hk with rfl | rfl
    exacts [hord 0 1 (hempty 0 1 (Or.inl ⟨rfl, rfl⟩) h1) (Or.inl ⟨rfl, rfl⟩), hord 1 0 (hempty 1 0 (Or.inr ⟨rfl, rfl⟩) h1) (Or.inr ⟨rfl, rfl⟩)]) hS (hS' k) (hres k)
  -- the common part in the two parts
  have hσ : ∀ k : Fin 3, k = 0 ∨ k = 1 → ∃ σ : (F.Xb 2).Srf.S → (F.Xb k).Srf.S, ∀ y, F.e k (σ y) = F.e 2 y := fun k hk => Classical.axiom_of_choice (r := fun y z => F.e k z = F.e 2 y) fun y => by
    have h1 : F.e 2 y ∈ range (F.e 0) ∩ range (F.e 1) := hint.symm ▸ mem_range_self y
    rcases hk with rfl | rfl
    exacts [h1.1, h1.2]
  have htop : ∀ k, (F.Xb k).B.top = 0 := fun k => ((Sb k).withT (hTb k)).top_eq
  -- a variation which is `0` at the part `0` is `0` at the common part
  have h02 : ∀ w, (partGerm G hd hs).dgb hyb 0 w = 0 → (partGerm G hd hs).dgb hyb 2 w = 0 := fun w hw => by
    refine Exists.elim (hσ 0 (Or.inl rfl)) fun σ hσ => ?_
    have a0 := (F.agree 0).cancel (F.agree 2) hσ
    refine Exists.elim (a0.exists_partIso (J := J) (h0 := htop 0) (hB := (F.Xb 0).hB) (hC := (F.Xb 2).hB)) fun τ hτ => ?_
    refine (CentreSetup.restr_onto ((Sb 0).withT (hTb 0)) ((Sb 2).withT (hTb 2)) (e₀ := σ) (h := a0) (h0 := htop 0) (τ := τ) (hc 0) (hc 2) hd hF hsec (hS' 0) (hS' 2) hτ.1 hτ.2 (Rel₀ := fun t t' => ∃ w, (partGerm G hd hs).dgb hyb 0 w = t ∧ (partGerm G hd hs).dgb hyb 2 w = t')
      (fun t => Exists.elim (onto 0 (Or.inl rfl) t) fun w hw => ⟨_, w, hw, rfl⟩) (isRestrPair_parts_of G hd hs S hT Sb hTb 0 2 hσ hτ.1 hτ.2 (hres 0) (hres 2)) (fun y hy => (hno y hy).elim) fun h1 => ?_).2 _ ⟨w, hw, rfl⟩
    have h3 : ((Sb 0).withT (hTb 0)).l = [] := List.eq_nil_iff_forall_not_mem.2 fun y _ => Exists.elim (h1 y.1) fun z hz => hno z ((a0.punct z).1 (hz ▸ y.2))
    rw [h3, hl₂]; rfl
  -- the parts
  refine Exists.elim (hσ 1 (Or.inr rfl)) fun σ hσ => ?_
  have a1 := (F.agree 1).cancel (F.agree 2) hσ
  refine Exists.elim ((F.agree 0).exists_partIso (J := J) (h0 := F.top) (hB := F.X.hB) (hC := (F.Xb 0).hB)) fun τ hτ => ?_
  refine Exists.elim ((F.agree 1).exists_partIso (J := J) (h0 := F.top) (hB := F.X.hB) (hC := (F.Xb 1).hB)) fun τ₁ hτ₁ => ?_
  refine Exists.elim (a1.exists_partIso (J := J) (h0 := htop 1) (hB := (F.Xb 1).hB) (hC := (F.Xb 2).hB)) fun τ₂ hτ₂ => ?_
  have tot₀ : ∀ t, ∃ t', ∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb 0 w = t' := fun t => Exists.elim (dg_surjective G hd hs t) fun w hw => ⟨_, w, hw, rfl⟩
  have tot₂ : ∀ t, ∃ t', ∃ w, (partGerm G hd hs).dgb hyb 1 w = t ∧ (partGerm G hd hs).dgb hyb 2 w = t' := fun t => Exists.elim (onto 1 (Or.inr rfl) t) fun w hw => ⟨_, w, hw, rfl⟩
  have r₂ := isRestrPair_parts_of G hd hs S hT Sb hTb 1 2 hσ (h := a1) (h0 := htop 1) hτ₂.1 hτ₂.2 (hres 1) (hres 2)
  have hcor : ∀ t, (∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb 0 w = 0) → ∃ t₁, (∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb 1 w = t₁) ∧ ∃ w, (partGerm G hd hs).dgb hyb 1 w = t₁ ∧ (partGerm G hd hs).dgb hyb 2 w = 0 := fun t ht =>
    Exists.elim ht fun w hw => ⟨_, ⟨w, hw.1, rfl⟩, w, rfl, h02 w hw.2⟩
  have hcov' : ∀ z, z ∈ range (F.e 0) ∨ z ∈ range (F.e 1) := fun z => hcov.superset (mem_univ z)
  have hint' : ∀ y, y ∈ range σ ↔ F.e 1 y ∈ range (F.e 0) := fun y => ⟨fun hy => Exists.elim hy fun z hz => (hint.superset ⟨z, (hσ z).symm.trans (congrArg (F.e 1) hz)⟩ : F.e 1 y ∈ range (F.e 0) ∩ range (F.e 1)).1, fun hy => Exists.elim (hint.subset ⟨hy, mem_range_self y⟩) fun z hz => ⟨z, (F.agree 1).emb.injective ((hσ z).trans hz)⟩⟩
  have hord' := fun h1 => hord 0 1 h1 (Or.inl ⟨rfl, rfl⟩)
  have r0 := isRestrPair_of G hd hs S hT Sb hTb 0 (h := F.agree 0) (h0 := F.top) hτ.1 hτ.2 (hres 0)
  have r1 := isRestrPair_of G hd hs S hT Sb hTb 1 (h := F.agree 1) (h0 := F.top) hτ₁.1 hτ₁.2 (hres 1)
  have ray0 := ray 0
  have ray1 := ray 1
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hS0 := hS' 0
  have hS1 := hS' 1
  have hS2 := hS' 2
  have k1 := hτ.1
  have k2 := hτ.2
  have k3 := hτ₁.1
  have k4 := hτ₁.2
  have k5 := hτ₂.1
  have k6 := hτ₂.2
  kernel_fill CentreSetup.fourBlocks with (S := S.withT hT) (S₀ := (Sb 0).withT (hTb 0)) (S₁ := (Sb 1).withT (hTb 1)) (S₂ := (Sb 2).withT (hTb 2)) (e₀ := F.e 0) (e₁ := F.e 1) (σ := σ) (h := F.agree 0) (h₁ := F.agree 1) (hσ := a1) (h0 := F.top) (h01 := htop 1) (τ := τ) (τ₁ := τ₁) (τ₂ := τ₂) (hcy := hcy) (hcy₀ := hc0) (hcy₁ := hc1) (hcy₂ := hc2) (hd := hd) (hF := hF) (hsec := hsec) (hT := hS) (hT₀ := hS0) (hT₁ := hS1) (hT₂ := hS2) (hτ := k1) (hcτ := k2) (hτ₁ := k3) (hcτ₁ := k4) (hτ₂ := k5) (hcτ₂ := k6) (Rel₁ := fun t t' => ∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb 1 w = t') (tot₀ := tot₀) (tot₂ := tot₂) (r₀ := r0) (r₁ := r1) (r₂ := r₂) (hcor := hcor) (ray₀ := ray0) (ray₁ := ray1) (hcov := hcov') (hint := hint') (hl₂ := hl₂) (hord := hord') (hl₁ := hl₁)

set_option maxHeartbeats 1600000 in
-- the types of the choices are large
/-- The same statement for given names of the four orientations. -/
theorem fourBlocks_or (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hcy : ∀ z, ¬ F.B.IsTrivialCyl z) (hcov : range (F.e 0) ∪ range (F.e 1) = univ) (hint : range (F.e 0) ∩ range (F.e 1) = range (F.e 2))
    (ray : ∀ k, ∀ y ∈ (F.Xb k).B.punct, ∃ r : ℝ, 0 < r ∧ (S.withT hT).d.ray (F.e k y) = r • tm (F.Xb k).Srf F.X.Srf (F.e k) y (((Sb k).withT (hTb k)).d.ray y))
    (hl₂ : ((Sb 2).withT (hTb 2)).l = []) (hord : ∀ k k' : Fin 3, ((Sb k').withT (hTb k')).l = [] → (k = 0 ∧ k' = 1 ∨ k = 1 ∧ k' = 0) → ((Sb k).withT (hTb k)).l.map (fun y => F.e k y.1) = (S.withT hT).l.map fun y => (y.1 : F.X.Srf.S))
    {l₁ : List (endSystem δ F.X.hB).Γ} (hl₁ : l₁.map (fun y => (y.1 : F.X.Srf.S)) = ((Sb 0).withT (hTb 0)).l.map (fun y => F.e 0 y.1) ++ ((Sb 1).withT (hTb 1)).l.map fun y => F.e 1 y.1)
    {T : ↥((partGerm G hd hs).point hys).T →L[ℝ] ↥((partGerm G hd hs).point hys).K} (hS : T ∈ ((partGerm G hd hs).point hys).linSet R.F) {T' : ∀ k, ↥((partGerm G hd hs).pointb hyb k).T →L[ℝ] ↥((partGerm G hd hs).pointb hyb k).K} (hS' : ∀ k, T' k ∈ ((partGerm G hd hs).pointb hyb k).linSet R.F)
    (hres : ∀ k w, (partGerm G hd hs).res hys hyb k (T ((partGerm G hd hs).dg hys w)) = T' k ((partGerm G hd hs).dgb hyb k w))
    {o : _} (ho : S.or hd hF hsec = o) {o₀ : _} (ho₀ : (Sb 0).or hd hF hsec = o₀) {o₁ : _} (ho₁ : (Sb 1).or hd hF hsec = o₁) {o₂ : _} (ho₂ : (Sb 2).or hd hF hsec = o₂) :
    Orientation.FourBlocks (ptOpr hF.2 _ hS) (readOr hF.2 hys o hS) (ptOpr hF.2 _ (hS' 0)) (readOr hF.2 (hyb 0) o₀ (hS' 0)) (ptOpr hF.2 _ (hS' 1)) (readOr hF.2 (hyb 1) o₁ (hS' 1))
      (ptOpr hF.2 _ (hS' 2)) (readOr hF.2 (hyb 2) o₂ (hS' 2)) (fun t t' => ∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb 0 w = t') (fun t t' => ∃ w, (partGerm G hd hs).dgb hyb 1 w = t ∧ (partGerm G hd hs).dgb hyb 2 w = t')
      (Weyl.koszulExp (ptPr (S.withT hT).𝒪 𝔉) (S.withT hT).l l₁).val := by
  have H := fourBlocks G hd hs S hT Sb hTb hF hsec hcy hcov hint ray hl₂ hord hl₁ hS hS' hres
  have e : (S.withT hT).or hd hF hsec = o := (congrArg (fun S => CentreSetup.or S hd hF hsec) (S.withT_eq hT)).trans ho
  have e₀ : ((Sb 0).withT (hTb 0)).or hd hF hsec = o₀ := (congrArg (fun S => CentreSetup.or S hd hF hsec) ((Sb 0).withT_eq (hTb 0))).trans ho₀
  have e₁ : ((Sb 1).withT (hTb 1)).or hd hF hsec = o₁ := (congrArg (fun S => CentreSetup.or S hd hF hsec) ((Sb 1).withT_eq (hTb 1))).trans ho₁
  have e₂ : ((Sb 2).withT (hTb 2)).or hd hF hsec = o₂ := (congrArg (fun S => CentreSetup.or S hd hF hsec) ((Sb 2).withT_eq (hTb 2))).trans ho₂
  subst e e₀ e₁ e₂
  exact H

end UnionSetup

/-! ## 4. The sign -/

theorem Weyl.neg_one_pow_val (a : ZMod 2) : (-1 : ℚ) ^ a.val = Weyl.χ a := by
  fin_cases a
  · exact (pow_zero _).trans Weyl.χ_zero.symm
  · exact (pow_one _).trans Weyl.χ_one.symm

section Sign

open Building

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

/-- The germ of a system of compatible charts whose parts are `W₁`, `W₂`, `W₁ ∩ W₂` is a germ of variations of `α = W₁ ∪ W₂` with these parts. -/
theorem UnionSetup.isCommonGerm {α : Building H 3 (δ.δ 0).δ} {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) (hcov : W₁ ∪ W₂ = univ) {x : R.S.A.X.PObj.Level 1} (F : UnionSetup R x (Fin 3)) (g : Building.Iso (bld F.hB) α)
    (hg : ∀ k, g.φ.φ '' range (F.e k) = commonParts W₁ W₂ k) {U : Set (F.X.Var 0)} (G : F.GermDom U) :
    range (F.e 0) ∪ range (F.e 1) = univ ∧ range (F.e 0) ∩ range (F.e 1) = range (F.e 2) ∧ IsCommonGerm h₁ h₂ hc F.T F.Tb (F.germ G) := by
  have hi : Injective (g.φ.φ '' ·) := g.φ.φ.injective.image_injective
  have e1 : range (F.e 0) ∪ range (F.e 1) = univ := hi ((image_union _ _ _).trans ((congrArg₂ (· ∪ ·) (hg 0) (hg 1)).trans (hcov.trans (image_univ_of_surjective g.φ.surjective).symm)))
  have e2 : range (F.e 0) ∩ range (F.e 1) = range (F.e 2) := hi ((image_inter g.φ.φ.injective).trans ((congrArg₂ (· ∩ ·) (hg 0) (hg 1)).trans (hg 2).symm))
  refine ⟨e1, e2, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact F.nonempty_isoCenter.map fun Φ => g.symm.trans Φ
  · exact (F.nonempty_isoCenterb 0).map fun Φ => (F.exists_partIso g 0 h₁ (hg 0)).choose.trans Φ
  · exact (F.nonempty_isoCenterb 1).map fun Φ => (F.exists_partIso g 1 h₂ (hg 1)).choose.trans Φ
  · exact (F.nonempty_isoCenterb 2).map fun Φ => (F.exists_partIso g 2 hc (hg 2)).choose.trans Φ
  · filter_upwards [G.isOpen.mem_nhds G.zero_mem] with w hw
    refine ⟨_, _, F.partSet_union e1 _, UnionSetup.restrictsToPart_germ G 0 hw, UnionSetup.restrictsToPart_germ G 1 hw, ?_⟩
    rw [F.partSet_inter e2]
    exact UnionSetup.restrictsToPart_germ G 2 hw

/-- The objects over the parts are smooth. -/
theorem UnionSetup.smooth_xb {x : R.S.A.X.PObj.Level 1} {𝒦 : Type} (F : UnionSetup R x 𝒦) {α : Building H 3 (δ.δ 0).δ} (g : Building.Iso (bld F.hB) α) (k : 𝒦) {W : Set α.dom.S} (hW : α.data.IsPart W 0 0) (hg : g.φ.φ '' range (F.e k) = W) : R.S.A.X.PObj.levelVal 1 (F.xb k) ∈ R.S.A.X.PObj.smoothSet :=
  (F.tb k).mem_smoothSet fun m => (F.exists_partIso g k hW hg).choose.symm.isLevel (hW.isBuilding (g.symm.isLevel (F.level m)) (by omega) (δ.δ m).pos)

/-- The exponent for the order of the punctures in the chart is the one for the points of the building. -/
theorem ChartData.koszulExp_eq {X : ChartData δ} (hl : ∀ m, (bld X.hB).IsLevel δ m) (𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u) [DecidableEq (endSystem δ X.hB).Γ] [DecidableEq X.Srf.S] {l l₁ : List (endSystem δ X.hB).Γ} (hn : l.Nodup) {a b : List X.Srf.S} (h : l.map (fun y => (y.1 : X.Srf.S)) = a) (h' : l₁.map (fun y => (y.1 : X.Srf.S)) = b)
    (hp : a.Perm b) : Weyl.koszulExp (ptPr 𝒪 𝔉) l l₁ = Weyl.koszulExp (Building.ptPar (czParity J) (bld X.hB)) a b :=
  Weyl.koszulExp_lift (Building.ptPar (czParity J) (bld X.hB)) (pt := fun y : (endSystem δ X.hB).Γ => (y.1 : X.Srf.S)) Subtype.val_injective (fun y => ChartData.ptPr_eq_czParity hl 𝒪 y) h h' hp (h ▸ hn.map Subtype.val_injective)

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

set_option maxHeartbeats 4000000 in
-- the types of the choices are large
/-- **The sign of a union with a common part**, for the orientations `limDeco`, buildings with one floor without interior breaking and with a marked sphere, and every system of compatible charts at a smooth object. The common part has no punctures; nodes are allowed. -/
theorem isBlockUnionSetup_limDeco (hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)
    {m : ℕ} (hm : 0 < m) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) :
    IsBlockUnionSetup (czParity J) hΦ (fun β => β.IsSmoothFloor ∧ β.IsMarked) (limDeco hd hX hF hft hsec hn hb) := by
  intro α _ hCls hcyl W₁ W₂ h₁ h₂ hc hcov hN hP d₁ d₂ dc x hx F g hg U G
  have hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet := fun b => match b with
    | 0 => F.smooth_xb g 0 h₁ (hg 0)
    | 1 => F.smooth_xb g 1 h₂ (hg 1)
    | 2 => F.smooth_xb g 2 hc (hg 2)
  have C := F.isCommonGerm h₁ h₂ hc hcov g hg G
  refine Exists.elim (exists_unionCentres hd hX hF hft hsec hn hb hCls.1 hcyl h₁ h₂ hc hcov hN hP d₁ d₂ dc F g hg hx hyb) fun g' K => ?_
  refine Exists.elim K fun f₁ K => Exists.elim K fun f₂ K => Exists.elim K fun fc K => Exists.elim K fun e K => Exists.elim K fun he K => Exists.elim K fun S K => Exists.elim K fun Sb K => Exists.elim K fun hT K => Exists.elim K fun hTb K => ?_
  refine ⟨f₁, f₂, fc, e, he.map_orbit.1, he.map_orbit.2, fun hys hyb' L Lb hrel hL hLb hsur hdim hval => ?_⟩
  have o := K.1
  have o₀ := K.2.1
  have o₁ := K.2.2.1
  have o₂ := K.2.2.2.1
  have ray := K.2.2.2.2.1
  have hl₂ : ((Sb 2).withT (hTb 2)).l = [] := List.eq_nil_iff_forall_not_mem.2 fun y _ => by
    have h1 : ∀ S' : CentreSetup R 𝔉 bp (hyb 2), S' = Sb 2 → S'.l = [] := fun S' h => h ▸ K.2.2.2.2.2.1
    exact List.not_mem_nil (h1 _ ((Sb 2).withT_eq (hTb 2)) ▸ ((Sb 2).withT (hTb 2)).all y)
  refine Exists.elim K.2.2.2.2.2.2 fun P₁ K => Exists.elim K fun N₁ K => Exists.elim K fun P₂ K => Exists.elim K fun N₂ K => ?_
  have q := K.1
  have q₀ := K.2.1
  have q₁ := K.2.2.1
  have hsg := K.2.2.2 (wpar_eq_zero_of_common (hF := hF) hn hd C.2.2 hN hP hyb hLb hsur hdim d₂ dc)
  -- the orders
  have hp : (P₂ ++ P₁ ++ (N₂ ++ N₁)).Perm (P₁ ++ N₁ ++ (P₂ ++ N₂)) := List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
  have hmem : ∀ y ∈ P₁ ++ N₁ ++ (P₂ ++ N₂), y ∈ (endSystem δ F.X.hB).Γ := fun y hy => by
    have h1 : y ∈ (S.withT hT).l.map (fun y => (y.1 : F.X.Srf.S)) := q.symm ▸ hp.mem_iff.2 hy
    exact Exists.elim (List.mem_map.1 h1) fun z hz => hz.2 ▸ z.2
  refine Exists.elim ((Set.range_list_map_coe _).superset hmem : P₁ ++ N₁ ++ (P₂ ++ N₂) ∈ range (List.map ((↑) : (endSystem δ F.X.hB).Γ → F.X.Srf.S))) fun l₁ hl₁ => ?_
  have hl₁' := hl₁.trans (congrArg₂ (· ++ ·) q₀ q₁).symm
  have hord : ∀ k k' : Fin 3, ((Sb k').withT (hTb k')).l = [] → (k = 0 ∧ k' = 1 ∨ k = 1 ∧ k' = 0) → ((Sb k).withT (hTb k)).l.map (fun y => F.e k y.1) = (S.withT hT).l.map fun y => (y.1 : F.X.Srf.S) := fun k k' h1 hk => by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2 := List.append_eq_nil_iff.1 (q₁.symm.trans (congrArg (List.map fun y => F.e 1 y.1) h1))
      exact q₀.trans (Eq.trans (by rw [h2.1, h2.2]; rfl) q.symm)
    · have h2 := List.append_eq_nil_iff.1 (q₀.symm.trans (congrArg (List.map fun y => F.e 0 y.1) h1))
      exact q₁.trans (Eq.trans (by rw [h2.1, h2.2, List.append_nil, List.append_nil]) q.symm)
  have hsgn : (-1 : ℚ) ^ ((Weyl.koszulExp (ptPr (S.withT hT).𝒪 𝔉) (S.withT hT).l l₁).val + 0) = faceSign (emptyMatching (Building.part h₁) (Building.part h₂)) d₁ d₂ (czParity J) :=
    (congrArg (fun k => (-1 : ℚ) ^ k) (add_zero _)).trans ((Weyl.neg_one_pow_val _).trans ((congrArg Weyl.χ (ChartData.koszulExp_eq F.level (S.withT hT).𝒪 (S.withT hT).nodup q hl₁ hp)).trans hsg.symm))
  -- the operators
  refine Exists.elim hL fun T hT' => ?_
  refine Exists.elim (Classical.axiom_of_choice hLb) fun T' hT'b => ?_
  have hres : ∀ k w, (UnionSetup.partGerm G hd hF.2.isScSmooth.1).res hx hyb k (T ((UnionSetup.partGerm G hd hF.2.isScSmooth.1).dg hx w)) = T' k ((UnionSetup.partGerm G hd hF.2.isScSmooth.1).dgb hyb k w) := fun k w =>
    congrFun ((UnionSetup.partGerm G hd hF.2.isScSmooth.1).related_chart hx hyb hrel (fun _ _ _ y => y.elim) hT'.2 (fun b => (hT'b b).2) w).1 k
  have FB := UnionSetup.fourBlocks_or G hd hF.2.isScSmooth.1 S hT Sb hTb hF hsec (fun z h1 => hcyl _ ((isTrivialCyl_iso g z).2 h1)) C.1 C.2.1 ray hl₂ hord hl₁' hT'.1 (fun b => (hT'b b).1) hres o o₀ o₁ o₂
  have hne : (range (F.e 0) ∩ range (F.e 1)).Nonempty := C.2.1.symm ▸ (F.Xb 2).nonempty_srf.elim fun y => ⟨_, mem_range_self y⟩
  refine FB _ fun Z₁ G₁ Y₁ H₁ Z₀ G₀ Y₂ H₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T₁ T₀ A₁ r₁ A₂ r₂ A Γ a₁ g₁ s B Γ₂ a₀ g₀ s' Θ Λ k I I' es es' hA hA₂ hq hcom => ?_
  have Z := blockSignOf_four hΦ hm hsec (limDeco hd hX hF hft hsec hn hb) (mark_subset_common C.2.2 hCls.2 hm hΦ (hval 2)) (𝔤 := UnionSetup.partGerm G hd hF.2.isScSmooth.1) C.2.2 hx hyb (UnionSetup.dg_surjective G hd hF.2.isScSmooth.1) e (fun b => match b with | 0 => d₁.map f₁ | 1 => d₂.map f₂ | 2 => dc.map fc) hrel hT'.1 hT'.2 (fun b => (hT'b b).1) (fun b => (hT'b b).2) hsur hdim hval
    I I' (fun w => hA _ _ ⟨w, rfl, rfl⟩) (fun w => hA₂ _ _ ⟨w, rfl, rfl⟩) k hq hcom (fun w h h' => UnionSetup.dg_eq_zero_of_restr (G := G) hx hyb C.1 hne h h')
  have hs : (-1 : ℚ) ^ (s + s') = faceSign (emptyMatching (Building.part h₁) (Building.part h₂)) d₁ d₂ (czParity J) := (congrArg₂ (fun a b => (-1 : ℚ) ^ (a + b)) es es').trans hsgn
  exact Z.trans (congrArg (fun c => c * _ * _ * _) hs)

end Sign

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["restr_onto", "isRestrPair_of", "isRestrPair_parts_of", "dgb_surjective", "fourBlocks", "fourBlocks_or", "isCommonGerm", "smooth_xb", "koszulExp_eq", "isBlockUnionSetup_limDeco"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
