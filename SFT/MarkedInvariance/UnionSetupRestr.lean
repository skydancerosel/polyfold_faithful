import SFT.MarkedInvariance.UnionFourRestr
import SFT.Invariance.UnionSetupSign

/-!
# The four operators of a union in compatible charts, with the restrictions of the tangent vectors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3.

A building with one floor and without trivial cylinders is the union of two parts, and the common part has no punctures.

* **`UnionSetup.fourBlocksRestr_or`**: the four operators at the centre of compatible charts have block forms with the same second factor, and the isomorphism of the second factors is compatible with the restriction to the part `1`. All dimensions of the kernels are allowed.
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

namespace UnionSetup

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {x : R.S.A.X.PObj.Level 1} {F : UnionSetup R x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hs : IsSection R.S.A.P R.F)
  {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hyb : ∀ k, R.S.A.X.PObj.levelVal 1 (F.xb k) ∈ R.S.A.X.PObj.smoothSet}
  (S : CentreSetup R 𝔉 bp hys) (hT : S.T = F.T) (Sb : ∀ k, CentreSetup R 𝔉 bp (hyb k)) (hTb : ∀ k, (Sb k).T = F.Tb k)

set_option maxHeartbeats 4000000 in
-- the types of the choices are large
/-- **The four operators at the centre of compatible charts.** The parts `0` and `1` cover the building and the part `2` is their common part; it has no punctures. `l₁` is the order of the punctures of the part `0`, followed by that of the part `1`. The second components of the restrictions to the part `1` are those of the vectors at the building. -/
theorem fourBlocksRestr (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hcy : ∀ z, ¬ F.B.IsTrivialCyl z) (hcov : range (F.e 0) ∪ range (F.e 1) = univ) (hint : range (F.e 0) ∩ range (F.e 1) = range (F.e 2))
    (ray : ∀ k, ∀ y ∈ (F.Xb k).B.punct, ∃ r : ℝ, 0 < r ∧ (S.withT hT).d.ray (F.e k y) = r • tm (F.Xb k).Srf F.X.Srf (F.e k) y (((Sb k).withT (hTb k)).d.ray y))
    (hl₂ : ((Sb 2).withT (hTb 2)).l = []) (hord : ∀ k k' : Fin 3, ((Sb k').withT (hTb k')).l = [] → (k = 0 ∧ k' = 1 ∨ k = 1 ∧ k' = 0) → ((Sb k).withT (hTb k)).l.map (fun y => F.e k y.1) = (S.withT hT).l.map fun y => (y.1 : F.X.Srf.S))
    {l₁ : List (endSystem δ F.X.hB).Γ} (hl₁ : l₁.map (fun y => (y.1 : F.X.Srf.S)) = ((Sb 0).withT (hTb 0)).l.map (fun y => F.e 0 y.1) ++ ((Sb 1).withT (hTb 1)).l.map fun y => F.e 1 y.1)
    {T : ↥((partGerm G hd hs).point hys).T →L[ℝ] ↥((partGerm G hd hs).point hys).K} (hS : T ∈ ((partGerm G hd hs).point hys).linSet R.F) {T' : ∀ k, ↥((partGerm G hd hs).pointb hyb k).T →L[ℝ] ↥((partGerm G hd hs).pointb hyb k).K} (hS' : ∀ k, T' k ∈ ((partGerm G hd hs).pointb hyb k).linSet R.F)
    (hres : ∀ k w, (partGerm G hd hs).res hys hyb k (T ((partGerm G hd hs).dg hys w)) = T' k ((partGerm G hd hs).dgb hyb k w)) :
    Orientation.FourBlocksRestr (ptOpr hF.2 _ hS) (readOr hF.2 hys ((S.withT hT).or hd hF hsec) hS) (ptOpr hF.2 _ (hS' 0)) (readOr hF.2 (hyb 0) (((Sb 0).withT (hTb 0)).or hd hF hsec) (hS' 0)) (ptOpr hF.2 _ (hS' 1)) (readOr hF.2 (hyb 1) (((Sb 1).withT (hTb 1)).or hd hF hsec) (hS' 1))
      (ptOpr hF.2 _ (hS' 2)) (readOr hF.2 (hyb 2) (((Sb 2).withT (hTb 2)).or hd hF hsec) (hS' 2)) (fun t t' => ∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb 0 w = t') (fun t t' => ∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb 1 w = t') (fun t t' => ∃ w, (partGerm G hd hs).dgb hyb 1 w = t ∧ (partGerm G hd hs).dgb hyb 2 w = t')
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
  kernel_fill CentreSetup.fourBlocksRestr with (S := S.withT hT) (S₀ := (Sb 0).withT (hTb 0)) (S₁ := (Sb 1).withT (hTb 1)) (S₂ := (Sb 2).withT (hTb 2)) (e₀ := F.e 0) (e₁ := F.e 1) (σ := σ) (h := F.agree 0) (h₁ := F.agree 1) (hσ := a1) (h0 := F.top) (h01 := htop 1) (τ := τ) (τ₁ := τ₁) (τ₂ := τ₂) (hcy := hcy) (hcy₀ := hc0) (hcy₁ := hc1) (hcy₂ := hc2) (hd := hd) (hF := hF) (hsec := hsec) (hT := hS) (hT₀ := hS0) (hT₁ := hS1) (hT₂ := hS2) (hτ := k1) (hcτ := k2) (hτ₁ := k3) (hcτ₁ := k4) (hτ₂ := k5) (hcτ₂ := k6) (Rel₁ := fun t t' => ∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb 1 w = t') (tot₀ := tot₀) (tot₂ := tot₂) (r₀ := r0) (r₁ := r1) (r₂ := r₂) (hcor := hcor) (ray₀ := ray0) (ray₁ := ray1) (hcov := hcov') (hint := hint') (hl₂ := hl₂) (hord := hord') (hl₁ := hl₁)

set_option maxHeartbeats 1600000 in
-- the types of the choices are large
/-- The same statement for given names of the four orientations. -/
theorem fourBlocksRestr_or (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hcy : ∀ z, ¬ F.B.IsTrivialCyl z) (hcov : range (F.e 0) ∪ range (F.e 1) = univ) (hint : range (F.e 0) ∩ range (F.e 1) = range (F.e 2))
    (ray : ∀ k, ∀ y ∈ (F.Xb k).B.punct, ∃ r : ℝ, 0 < r ∧ (S.withT hT).d.ray (F.e k y) = r • tm (F.Xb k).Srf F.X.Srf (F.e k) y (((Sb k).withT (hTb k)).d.ray y))
    (hl₂ : ((Sb 2).withT (hTb 2)).l = []) (hord : ∀ k k' : Fin 3, ((Sb k').withT (hTb k')).l = [] → (k = 0 ∧ k' = 1 ∨ k = 1 ∧ k' = 0) → ((Sb k).withT (hTb k)).l.map (fun y => F.e k y.1) = (S.withT hT).l.map fun y => (y.1 : F.X.Srf.S))
    {l₁ : List (endSystem δ F.X.hB).Γ} (hl₁ : l₁.map (fun y => (y.1 : F.X.Srf.S)) = ((Sb 0).withT (hTb 0)).l.map (fun y => F.e 0 y.1) ++ ((Sb 1).withT (hTb 1)).l.map fun y => F.e 1 y.1)
    {T : ↥((partGerm G hd hs).point hys).T →L[ℝ] ↥((partGerm G hd hs).point hys).K} (hS : T ∈ ((partGerm G hd hs).point hys).linSet R.F) {T' : ∀ k, ↥((partGerm G hd hs).pointb hyb k).T →L[ℝ] ↥((partGerm G hd hs).pointb hyb k).K} (hS' : ∀ k, T' k ∈ ((partGerm G hd hs).pointb hyb k).linSet R.F)
    (hres : ∀ k w, (partGerm G hd hs).res hys hyb k (T ((partGerm G hd hs).dg hys w)) = T' k ((partGerm G hd hs).dgb hyb k w))
    {o : _} (ho : S.or hd hF hsec = o) {o₀ : _} (ho₀ : (Sb 0).or hd hF hsec = o₀) {o₁ : _} (ho₁ : (Sb 1).or hd hF hsec = o₁) {o₂ : _} (ho₂ : (Sb 2).or hd hF hsec = o₂) :
    Orientation.FourBlocksRestr (ptOpr hF.2 _ hS) (readOr hF.2 hys o hS) (ptOpr hF.2 _ (hS' 0)) (readOr hF.2 (hyb 0) o₀ (hS' 0)) (ptOpr hF.2 _ (hS' 1)) (readOr hF.2 (hyb 1) o₁ (hS' 1))
      (ptOpr hF.2 _ (hS' 2)) (readOr hF.2 (hyb 2) o₂ (hS' 2)) (fun t t' => ∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb 0 w = t') (fun t t' => ∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb 1 w = t') (fun t t' => ∃ w, (partGerm G hd hs).dgb hyb 1 w = t ∧ (partGerm G hd hs).dgb hyb 2 w = t')
      (Weyl.koszulExp (ptPr (S.withT hT).𝒪 𝔉) (S.withT hT).l l₁).val := by
  have H := fourBlocksRestr G hd hs S hT Sb hTb hF hsec hcy hcov hint ray hl₂ hord hl₁ hS hS' hres
  have e : (S.withT hT).or hd hF hsec = o := (congrArg (fun S => CentreSetup.or S hd hF hsec) (S.withT_eq hT)).trans ho
  have e₀ : ((Sb 0).withT (hTb 0)).or hd hF hsec = o₀ := (congrArg (fun S => CentreSetup.or S hd hF hsec) ((Sb 0).withT_eq (hTb 0))).trans ho₀
  have e₁ : ((Sb 1).withT (hTb 1)).or hd hF hsec = o₁ := (congrArg (fun S => CentreSetup.or S hd hF hsec) ((Sb 1).withT_eq (hTb 1))).trans ho₁
  have e₂ : ((Sb 2).withT (hTb 2)).or hd hF hsec = o₂ := (congrArg (fun S => CentreSetup.or S hd hF hsec) ((Sb 2).withT_eq (hTb 2))).trans ho₂
  subst e e₀ e₁ e₂
  exact H

end UnionSetup

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["fourBlocksRestr", "fourBlocksRestr_or"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
