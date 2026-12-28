import SFT.Orientation.UnionSplit
import SFT.Orientation.FourOperators

/-!
# The operator at a building over the operator at a part of it

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and §18.3–18.4.

Let `y` be an object whose building has one floor, without nodes and trivial cylinders, and is divided into a part `true` and a part `false`, and let `y'` be an object whose building is the part `true`. The tangent vectors at `y` restrict to tangent vectors at `y'`.

* `CentreSetup.PartRel`: the properties of the restriction which are used: every tangent vector has a restriction, with the same values and the same variation up to a shift, and the operators `T`, `T'` commute with the restriction.
* **`CentreSetup.exists_isSplit`**: the operator `T` has the block form of `SFT/Orientation/FourOperators.lean` over the operator `T'`, and the orientation at `y` is the sum of the one at `y'` and of the orientation `partOr` of the part `false`, up to the sign of the order of the punctures.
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
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- The points with constraints on the part `true`. -/
theorem part_points_true {X : NodedSurface} {W : EndSystem X} (𝒰 : W.Partition Bool) {K : Type} {𝓁 : FloorLevels W K} {P : Type} {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] (𝒦 : PointCon 𝓁 ι P N) (hΥ : ∀ k, ∀ x ∈ 𝓁.Υ k, x ∈ 𝒰.U true) (Z₀ : Set X.S) :
    𝒰.val true ⁻¹' (Z₀ ∪ range 𝒦.pt) = 𝒰.val true ⁻¹' Z₀ ∪ range (𝒦.onPart hΥ).pt := by
  ext y
  exact or_congr Iff.rfl ⟨fun ⟨q, hq⟩ => ⟨⟨q, hq ▸ pval_mem (hU := 𝒰.closed true) y⟩, pval_injective (hU := 𝒰.closed true) ((𝒦.val_ptAt true _).trans hq)⟩, fun ⟨q, hq⟩ => ⟨q.1, (𝒦.val_ptAt true q).symm.trans (congrArg _ hq)⟩⟩

section Split

attribute [local instance 10] Classical.propDecidable

/-- **Two elements of the part `true` with the same values and the same variation** are equal: `q` is described on the part, `w` on the whole surface. -/
theorem UnionData.eq_fst {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] [DecidableEq W.Γ] {a : X.S → ℝ} {u : X.S → Q} {𝒜 : Ambient J Φ} {h : W.IsSmoothCylMap J.Jtilde a u} {D₀ : PunctChoice W J a u} {𝒰 : W.Partition Bool} [∀ i, Fintype (𝒰.sys i).Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] {Z₀ : Set X.S}
    (U : UnionData 𝒜 h D₀ 𝒰 Z₀) (𝒪 : OrbitData W J a u) (hW : W.pts ⊆ Z₀) {q : U.LT} (w : U.LT × U.X₁) {Z₁ : Set (𝒰.surf true).S} (hZ : Z₁ = 𝒰.val true ⁻¹' Z₀) {φ φ' : (𝒰.surf true).S → ℝ × (ι → ℝ)} {A : Omega01 (𝒰.surf true).j} {r₀ r₁ r₂ : ℝ}
    (h4 : VarRel Φ (𝒰.sys true).pts (fun y => a (𝒰.val true y)) (fun y => u (𝒰.val true y)) (𝒰.val true ⁻¹' Z₀) (U.vals true (U.qP 𝒪 hW w true)) ((U.part true).A (U.qP 𝒪 hW w true).1) φ A r₂)
    (h3 : VarRel Φ (𝒰.sys true).pts (fun y => a (𝒰.val true y)) (fun y => u (𝒰.val true y)) Z₁ (U.vals true (U.qT 𝒪 hW q)) ((U.part true).A (U.qT 𝒪 hW q).1) φ' A r₁) (hφ : ∀ y ∉ (𝒰.sys true).pts, φ' y = φ y + (r₀, 0)) : q = w.1 := by
  have : Nonempty (𝒰.surf true).S := ⟨U.p true⟩
  subst hZ
  have h5 := (h4.trans (VarRel.of_shift rfl hφ)).trans h3.symm
  exact (VarRel.eq_of_floor (𝒰.orbits 𝒪 true).hasOrbitEnds rfl (pts_part 𝒰 (U.pts_subset hW) true) (part_points_true 𝒰 U.𝒦 U.hΥ Z₀) (holFields_part 𝒰 U.p true U.hol) (U.𝒦.isTransversal_onPart 𝒰 𝒜 h U.hΥ U.ht) h5).1.symm

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {δ : WeightSequence J} {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)}
  {X₀ : NodedSurface} {W₀ : EndSystem X₀} (𝒜 : Ambient J Φ) {u₀ : X₀.S → Q} (e : X₀.Iso S.T.i.X.Srf) [Fintype W₀.Γ] [DecidableEq W₀.Γ]
  {a₀ : X₀.S → ℝ} (h₀ : W₀.IsSmoothCylMap J.Jtilde a₀ u₀)
  {x' : R.S.A.X.PObj.Level 1} {hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet} (S' : CentreSetup R 𝔉 bp hys') {p' : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x')}
  {𝒰 : W₀.Partition Bool} [∀ i, Fintype (𝒰.sys i).Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] (e' : (𝒰.surf true).Iso S'.T.i.X.Srf)

variable (𝒰) in
/-- **The tangent vectors at `x'` are the restrictions of those at `x` to the part `true`**, and the operators `T`, `T'` commute with the restriction. -/
structure CentreSetup.PartRel (pt : ∀ i, (𝒰.surf i).S) (T : ↥p.T →L[ℝ] ↥p.K) (T' : ↥p'.T →L[ℝ] ↥p'.K) (Rel : ↥p.T → ↥p'.T → Prop) : Prop where
  total : ∀ t, ∃ t', Rel t t'
  reads : ∀ t t', Rel t t' → ∀ φ A, S.Reads W₀ 𝒜 u₀ e t φ A → ∃ r : ℝ, S'.Reads (𝒰.sys true) 𝒜 (fun y => u₀ (𝒰.val true y)) e' t' (fun y => φ (𝒰.val true y) + (r, 0)) ((𝒰.emb pt true).pullΩ A)
  op : ∀ t t', Rel t t' → ∀ ζ ζ', S.IsReadK 𝒜 h₀ e p (T t) ζ → S'.IsReadK 𝒜 (𝒰.restr_map h₀ true) e' p' (T' t') ζ' → (((isSplit_map 𝒜 h₀ 𝒰).formU (le_refl 2) 0).symm ζ).1 = ζ'

variable {S 𝒜 e h₀ S' e'}
variable (hc : CompatOn e W₀ (endSystem δ S.T.i.X.hB)) {r : X₀.S → ℝ} (hlc : IsLocallyConstant r) (hx : ∀ z ∉ W₀.pts, a₀ z = S.T.i.X.B.a (e.φ z) + r z) (hu : ∀ z ∉ W₀.pts, u₀ z = S.T.i.X.B.u (e.φ z))
  (hc' : CompatOn e' (𝒰.sys true) (endSystem δ S'.T.i.X.hB)) {r' : (𝒰.surf true).S → ℝ} (hlc' : IsLocallyConstant r') (hx' : ∀ z ∉ (𝒰.sys true).pts, a₀ (𝒰.val true z) = S'.T.i.X.B.a (e'.φ z) + r' z) (hu' : ∀ z ∉ (𝒰.sys true).pts, u₀ (𝒰.val true z) = S'.T.i.X.B.u (e'.φ z))

set_option maxHeartbeats 4000000 in
/-- **The operator at a building over the operator at a part.** `A` and `Γ` are the coordinates of the tangent space and of the fibre at the building on the two parts, `a₁` and `g₁` those of the tangent space and of the fibre at the part. -/
theorem CentreSetup.exists_isSplit (hcy : ∀ z, ¬ S.T.i.X.B.IsTrivialCyl z) (hcy' : ∀ z, ¬ S'.T.i.X.B.IsTrivialCyl z) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F) {T' : ↥p'.T →L[ℝ] ↥p'.K} (hT' : T' ∈ p'.linSet R.F)
    {D₀ : PunctChoice W₀ J a₀ u₀} (U : UnionData 𝒜 h₀ D₀ 𝒰 (e.φ ⁻¹' S.T.i.X.B.special)) (hW : W₀.pts ⊆ e.φ ⁻¹' S.T.i.X.B.special) (hsp : e'.φ ⁻¹' S'.T.i.X.B.special = 𝒰.val true ⁻¹' (e.φ ⁻¹' S.T.i.X.B.special))
    {Rel : ↥p.T → ↥p'.T → Prop} (hR : CentreSetup.PartRel S 𝒜 e h₀ S' 𝒰 e' U.p T T' Rel)
    {𝒪 : OrbitData W₀ J a₀ u₀} (hU : 𝒪.Uses 𝔉 0) {l₀ : List W₀.Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀) (e₁ : S.l = l₀.map (along_map hc 𝒜 hlc hx hu h₀ S.h).pt) (hϑ : ∀ x, Angle (𝒪.φ x) (e.chart (S.𝒪.φ ((along_map hc 𝒜 hlc hx hu h₀ S.h).pt x))) 0)
    {lA : List (𝒰.sys true).Γ} (hA : lA.Nodup) (hA' : ∀ x, x ∈ lA) (e₁' : S'.l = lA.map (along_map hc' 𝒜 hlc' hx' hu' (𝒰.restr_map h₀ true) S'.h).pt) (hϑ' : ∀ x, Angle ((𝒰.orbits 𝒪 true).φ x) (e'.chart (S'.𝒪.φ ((along_map hc' 𝒜 hlc' hx' hu' (𝒰.restr_map h₀ true) S'.h).pt x))) 0)
    {lB : List (𝒰.sys false).Γ} (hB : lB.Nodup) (hB' : ∀ x, x ∈ lB) (hp : (lA.map (Partition.IsSplit.pt 𝒰 true) ++ lB.map (Partition.IsSplit.pt 𝒰 false)).Perm l₀) :
    ∃ (A : ↥p.T ≃L[ℝ] U.LT × U.X₁) (Γ : ↥p.K ≃L[ℝ] ((mapBundle 𝒜 (𝒰.restr_map h₀ true)).sp 2 (le_refl 2)) 0 × ((mapBundle 𝒜 (𝒰.restr_map h₀ false)).sp 2 (le_refl 2)) 0) (a₁ : ↥p'.T ≃L[ℝ] U.LT) (g₁ : ↥p'.K ≃L[ℝ] ((mapBundle 𝒜 (𝒰.restr_map h₀ true)).sp 2 (le_refl 2)) 0),
      Orientation.IsSplit (ptOpr hF.2 p hT) (readOr hF.2 hys (S.or hd hF hsec) hT) (ptOpr hF.2 p' hT') (readOr hF.2 hys' (S'.or hd hF hsec) hT') (U.splitT 𝒪 hW).op (U.opF 𝒪 hW)
        (partOr (𝒪 := 𝒪) 𝒜 h₀ D₀ (le_refl 2) 0 𝒰 U.p U.𝒱 U.κ U.hκ (U.pts_subset hW) U.𝒦 U.ht U.c₁ (mapOr 𝒜 (𝒰.restr_map h₀ false) (le_refl 2) (hU.part false) hB hB')) A Γ a₁ g₁
        (Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ (lA.map (Partition.IsSplit.pt 𝒰 true) ++ lB.map (Partition.IsSplit.pt 𝒰 false))).val ∧
      (∀ t t', Rel t t' → a₁ t' = (A t).1) ∧ (∀ t : ↥p.T, ∃ φ A', S.Reads W₀ 𝒜 u₀ e t φ A') ∧
      (∀ (t : ↥p.T) φ A', S.Reads W₀ 𝒜 u₀ e t φ A' → ∃ r, ∀ i, VarRel Φ (𝒰.sys i).pts (fun y => a₀ (𝒰.val i y)) (fun y => u₀ (𝒰.val i y)) (𝒰.val i ⁻¹' (e.φ ⁻¹' S.T.i.X.B.special)) (U.vals i (U.qP 𝒪 hW (A t) i)) ((U.part i).A (U.qP 𝒪 hW (A t) i).1) (fun y => φ (𝒰.val i y)) ((𝒰.emb U.p i).pullΩ A') r) ∧
      (∀ k, S.IsReadK 𝒜 h₀ e p k ((isSplit_map 𝒜 h₀ 𝒰).formU (le_refl 2) 0 (Γ k))) := by
  have : Nonempty X₀.S := ⟨U.y⟩
  have : Nonempty (𝒰.surf true).S := ⟨U.p true⟩
  have hZ := (part_points_true 𝒰 U.𝒦 U.hΥ (e.φ ⁻¹' S.T.i.X.B.special)).trans (congrArg (· ∪ range (U.𝒦.onPart U.hΥ).pt) hsp.symm)
  have hP : ∀ q, (U.𝒦.onPart U.hΥ).pt q ∉ e'.φ ⁻¹' S'.T.i.X.B.special := fun q hq => by
    have h1 : 𝒰.val true ((U.𝒦.onPart U.hΥ).pt q) ∈ e.φ ⁻¹' S.T.i.X.B.special := (Set.ext_iff.1 hsp ((U.𝒦.onPart U.hΥ).pt q)).1 hq
    exact U.notMem q.1 ((U.𝒦.val_ptAt true q).subst (motive := (· ∈ e.φ ⁻¹' S.T.i.X.B.special)) h1)
  refine Exists.elim (S.exists_split 𝒜 h₀ hc hlc hx hu hcy hd hF hsec hT U hW hU hl hl' e₁ hϑ hA hA' hB hB' hp).2 fun A B => Exists.elim B fun Γ B => Exists.elim B fun n B => ?_
  have h0 := (S.exists_split 𝒜 h₀ hc hlc hx hu hcy hd hF hsec hT U hW hU hl hl' e₁ hϑ hA hA' hB hB' hp).1
  refine Exists.elim (S'.exists_glue_any (𝒜 := 𝒜) (K := Unit) (𝒰.restr_map h₀ true) hc' hlc' hx' hu' hcy' hd hF hsec hT' (𝒰.choice D₀ true) (U.part true) rfl (U.𝒦.onPart U.hΥ) (pts_part 𝒰 (U.pts_subset hW) true) (U.𝒦.isTransversal_onPart 𝒰 𝒜 h₀ U.hΥ U.ht) U.c₂ hZ hP (holFields_part 𝒰 U.p true U.hol)
    (hU.part true) hA hA' e₁' hϑ') fun α G => Exists.elim G fun γ G => Exists.elim G fun nc G => ?_
  have h1 : ∀ t t', Rel t t' → α.symm t' = (A t).1 := fun t t' hr => by
    refine Exists.elim (h0 t) fun φ hh => Exists.elim hh fun A' hφ => ?_
    refine Exists.elim (hR.reads t t' hr φ A' hφ) fun r₀ h2 => ?_
    refine Exists.elim (G.2.1 t' _ _ h2) fun r₁ h3 => ?_
    refine Exists.elim (B.1 t φ A' hφ) fun r₂ h4 => ?_
    exact U.eq_fst 𝒪 hW (A t) hsp (h4 true) h3 fun _ _ => rfl
  refine ⟨A, Γ, α.symm, γ.symm, ⟨fun t t₁ ht => ?_, ⟨n, nc.symm, B.2.2.trans ?_⟩⟩, h1, h0, B.1, B.2.1⟩
  · refine Exists.elim (hR.total t) fun t' hr => ?_
    have e2 : t₁ = t' := α.symm.injective (ht.trans (h1 t t' hr).symm)
    have h2 := hR.op t t' hr _ _ (B.2.1 (T t)) (G.2.2.1 (T' t'))
    exact (congrArg (fun q => γ.symm (T' q)) e2).trans (h2.symm.trans (congrArg Prod.fst (((isSplit_map 𝒜 h₀ 𝒰).formU (le_refl 2) 0).symm_apply_apply (Γ (T t)))))
  · refine congrArg (fun o => Orientation.sgZ _ (sumRay o _)) ?_
    exact ((congrArg (glue nc.symm) G.2.2.2.symm).trans (glue_symm_glue nc _)).symm

end Split

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_isSplit", "PartRel", "part_points_true", "eq_fst"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
