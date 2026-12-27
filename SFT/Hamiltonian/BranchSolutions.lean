import SFT.Hamiltonian.BranchProduct
import SFT.Hamiltonian.IndexSolutions

/-!
# The branches of a consistent perturbation at a solution

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 18; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2.

`Λ` is a consistent perturbation of `∂̄_J̃` over `𝒰`, and `α` a solution. By (P2) the weights at the buildings near `α` with the same interfaces are the products of the weights at the pieces. Here the same is shown for the branches.

* `ConsistentPerturbation.isProductAlong`: (P2) along a germ of variations of `α` together with its pieces;
* **`ConsistentPerturbation.sum_branches_eq_prod`**: `∑_L T(∂̄_J̃,Λ)(α)(L) S(L) = ∏_p ∑_{L_p} T(∂̄_J̃,Λ)(α_p)(L_p) S_p(L_p)`, where `p` runs over the pieces of `α` which are not trivial cylinders, for functions with `S(L) = ∏_p S_p(L_p)` whenever `L` restricts to the operators `L_p`;
* **`ConsistentPerturbation.exists_branch_product`**: every solution has a germ for which this holds.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15
open SFT.Fredholm (Ambient tanMap)

noncomputable section

/-- A linear map of the vector part of a chart vanishes on the difference of two vectors with the same image. -/
theorem Polyfold.SBLocalization.map_chart_sub {A : SEP} {F : Type*} [AddCommGroup F] [Module ℝ F] (c : StrongBundleChart A.X.PObj A.P) {y : A.Obj} (hy : y ∈ c.φ.source) (ν : c.F 0 →ₗ[ℝ] F) {w w' : A.P ⁻¹' {y}} (h : ν (c w.1).2 = ν (c w'.1).2) : ν (c (w - w').1).2 = 0 := by
  have h1 : (c (w - w').1).2 = (c w.1).2 - (c w'.1).2 := map_sub (c.fiberLin hy) w w'
  rw [h1, map_sub, h, sub_self]

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- The value of `Λ` at a vector is the value at the pair (building, form). -/
theorem pullΛ_form {R : CRRep δ} {x y : R.S.A.Obj} {T : ChartTriv R x} (hy : y ∈ T.V) (Λ : FormSpace δ → ℚ≥0) (w : R.S.A.P ⁻¹' {y}) : pullΛ R Λ w.1 = Λ (formClass (T.bld y) (Forms.up _ (T.form y w))) :=
  congrArg Λ ((ChartTriv.π_form hy w).trans (π_pair_eq_formClass _ _))

/-- The value of `Λ` at a vector which belongs to a pair. -/
theorem pullΛ_isPair {R : CRRep δ} {w' : R.S.A.W} {β : Building H 3 (δ.δ 0).δ} {e : β.mu δ 0} (h : IsPair R w' β e) (Λ : FormSpace δ → ℚ≥0) : pullΛ R Λ w' = Λ (formClass β (Forms.up _ e)) := by
  obtain ⟨m, h1⟩ := h
  exact congrArg Λ (h1.trans (π_pair_eq_formClass _ _))

/-- The product formula for a vector of positive weight, for a partition of the floors and a function for each part. -/
theorem pullΛ_eq_prod {R : CRRep δ} {x y : R.S.A.Obj} {T : ChartTriv R x} [(T.bld y).Partition] (hy : y ∈ T.V) {Λ : FormSpace δ → ℚ≥0} {Θ : (T.bld y).floorPieces → FormSpace δ → ℚ≥0} (hp : ∀ e : (T.bld y).Forms, IsProductAt (Λ (formClass (T.bld y) e)) Θ e) (w : R.S.A.P ⁻¹' {y}) (hw : 0 < pullΛ R Λ w.1) :
    VanishesOnCyl (Forms.up _ (T.form y w)) ∧ pullΛ R Λ w.1 = ∏ p : (T.bld y).floorPieces, Θ p (formClass ((T.bld y).piece p) (Forms.up _ (pieceForm p (T.form y w)))) := by
  classical
  have h1 := pullΛ_form hy Λ w
  have h2 := hp (Forms.up _ (T.form y w))
  unfold IsProductAt at h2
  have h3 : VanishesOnCyl (Forms.up _ (T.form y w)) := by
    by_contra h4
    rw [if_neg h4] at h2
    exact absurd (h1.trans h2) hw.ne'
  refine ⟨h3, h1.trans ?_⟩
  rw [if_pos h3] at h2
  exact h2.trans (Finset.prod_congr rfl fun p _ => congrArg (fun e => Θ p (formClass ((T.bld y).piece p) e)) (up_pieceForm p (T.form y w)).symm)

/-- Two vectors whose forms vanish on the trivial cylinders are equal if the form of the difference vanishes on the parts. -/
theorem eq_of_forms {R : CRRep δ} {x y : R.S.A.Obj} {T : ChartTriv R x} [(T.bld y).Partition] (hy : y ∈ T.V) {w w' : R.S.A.P ⁻¹' {y}} (h : VanishesOnCyl (Forms.up _ (T.form y w))) (h' : VanishesOnCyl (Forms.up _ (T.form y w')))
    (hd : ∀ c : (T.bld y).floorPieces, ∀ z ∈ pieceSet c, (T.form y (w - w')).1 z = 0) : w = w' := by
  have h1 : T.form y (w - w') = 0 := by
    refine Building.eq_zero_of_pieces (fun z hz => ?_) hd
    have e1 : (T.form y w).1 z = 0 := h z hz
    have e2 : (T.form y w').1 z = 0 := h' z hz
    have e3 : (T.form y (w - w')).1 z = (T.form y w).1 z - (T.form y w').1 z := by rw [map_sub]; rfl
    exact e3.trans (by rw [e1, e2, sub_zero])
  exact sub_eq_zero.1 (ChartTriv.form_injective hy (h1.trans (map_zero _).symm))

set_option maxHeartbeats 1000000 in
/-- **A product formula along a germ of variations**, for a partition of the floors: if along the germ `Λ` is the product of functions `Λ_b` at the parts, then the weight of a vector is the product of the weights of its restrictions to the parts, and a vector of positive weight is determined by these restrictions, since it vanishes on the trivial cylinders. -/
theorem isProductAlong_of_isProductAt [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {R : CRRep δ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {B : Type} [Fintype B] {xb : B → R.S.A.X.PObj.Level 1}
    {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) {Λ : FormSpace δ → ℚ≥0} {Λb : B → FormSpace δ → ℚ≥0}
    (hp : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), u ∈ 𝔤.U → ∃ e : B ≃ (T.bld (𝔤.pt u)).floorPieces, (∀ b, RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) (e b) fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2) ∧
      ∀ e₁ : (T.bld (𝔤.pt u)).Forms, IsProductAt (Λ (formClass (T.bld (𝔤.pt u)) e₁)) (fun p => Λb (e.symm p)) e₁) : 𝔤.IsProductAlong (pullΛ R Λ) fun b => pullΛ R (Λb b) := by
  classical
  filter_upwards [hp, 𝔤.isOpen.mem_nhds 𝔤.zero_mem] with u h1 hu
  have hV := 𝔓.mem_V u hu
  obtain ⟨e', he', h2⟩ := h1 hu
  have hp := pullΛ_eq_prod hV h2
  constructor
  · intro w hw hpos
    choose w' h6 h7 using fun b => (he' b).exists_isPair (𝔓.mem_Vb b u hu) ⟨w, hw⟩
    refine ⟨fun b => (w' b).1, fun b => ⟨(w' b).2, h6 b⟩, (hp ⟨w, hw⟩ hpos).2.trans ((e'.prod_comp _).symm.trans (Finset.prod_congr rfl fun b _ => ?_))⟩
    exact (congrFun (congrArg Λb (e'.symm_apply_apply b)) _).trans (pullΛ_isPair (h7 b) (Λb b)).symm
  · intro w w' hw hw' hpos hpos' hn
    have hy : 𝔤.pt u ∈ 𝔤.c.φ.source := 𝔤.c.φ.symm_mapsTo (𝔤.maps_g hu)
    have key : ∀ c : (T.bld (𝔤.pt u)).floorPieces, ∀ z ∈ pieceSet c, (T.form (𝔤.pt u) (⟨w, hw⟩ - ⟨w', hw'⟩)).1 z = 0 := e'.surjective.forall.2 fun b z hz =>
      (he' b).form_eq_zero_of_chart ((𝔤.cb b).φ.symm_mapsTo (𝔤.maps_gb b hu)) (Polyfold.SBLocalization.map_chart_sub 𝔤.c hy (𝔤.n b u) (w := ⟨w, hw⟩) (w' := ⟨w', hw'⟩) (hn b)) hz
    exact congrArg Subtype.val (eq_of_forms (w := ⟨w, hw⟩) (w' := ⟨w', hw'⟩) hV (hp ⟨w, hw⟩ hpos).1 (hp ⟨w', hw'⟩ hpos').1 key)

namespace ConsistentPerturbation

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

section Pieces

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {B : Type} [Fintype B] {xb : B → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι}

set_option maxHeartbeats 1000000 in
include h in
/-- **(P2) along the germ**: near a solution on its stratum the weight of a vector is the product of the weights of its restrictions to the pieces, and a vector of positive weight is determined by these restrictions, since it vanishes on the trivial cylinders. -/
theorem isProductAlong (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (hface : IsFaceGerm T xb Tb 𝔤) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ 𝒰) (hxb : ∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) ∈ 𝒰) : 𝔤.IsProductAlong (pullΛ R Λ) fun _ => pullΛ R Λ := by
  classical
  have h1 : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, R.g (𝔤.ptb b u) ∈ 𝒰 := eventually_all.2 fun b => by
    have h2 : ContinuousAt (𝔤.ptb b) 0 :=
      ((𝔤.cb b).φ.continuousOn_invFun.comp (𝔤.smooth_gb b).isSc1.isSc0.continuousOn_base (𝔤.maps_gb b)).continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)
    have h3 := h2.tendsto
    rw [𝔤.ptb_zero] at h3
    exact ((continuous_g R).continuousAt.tendsto.comp h3).eventually (h.isOpen.mem_nhds (hxb b))
  have h2 : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), R.g (𝔤.pt u) ∈ 𝒰 := by
    have h3 := 𝔤.continuousAt_pt.tendsto
    rw [𝔤.pt_zero] at h3
    exact ((continuous_g R).continuousAt.tendsto.comp h3).eventually (h.isOpen.mem_nhds hx)
  refine isProductAlong_of_isProductAt 𝔓 ?_
  filter_upwards [h1, h2] with u h3 h4 hu
  obtain ⟨e', he'⟩ := hface.pieces u hu
  have h8 : buildingClass δ (T.bld (𝔤.pt u)) ∈ 𝒰 := (buildingClass_bld T (𝔓.mem_V u hu)).symm ▸ h4
  exact ⟨e', he', h.product (T.bld (𝔤.pt u)) h8 fun p => by
    obtain ⟨b, rfl⟩ := e'.surjective p
    exact (g_of_restrictsTo (he' b) (𝔓.mem_Vb b u hu)) ▸ h3 b⟩

include h hR hF in
/-- **The branches at a solution are the products of the branches at its pieces, and the weights multiply.** Let `𝔤` be a germ of variations of the solution over `x` together with its pieces, which lie over the `x_b`. Let `S`, `S_b` be functions of the operators with `S(L) = ∏_b S_b(L_b)` whenever the
operator `L` of a branch at `x` restricts to the operators `L_b` of branches at the `x_b`. Then `∑_L T(∂̄_J̃,Λ)(x)(L) S(L) = ∏_b ∑_{L_b} T(∂̄_J̃,Λ)(x_b)(L_b) S_b(L_b)`. In the application `S(L)`, `S_b(L_b)` are the signs of the operators for orientations which are compatible. -/
theorem sum_branches_eq_prod (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (hface : IsFaceGerm T xb Tb 𝔤) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α)
    {K : Type*} [CommSemiring K] (c : ℚ≥0 →+* K) {S : (R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) → K} {Sb : ∀ b, (R.S.A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb b)}) → K}
    (hS : ∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∀ Lb, (∀ b, Lb b ∈ (linearization R.F (pullΛ R Λ) (xb b)).support) → 𝔤.Related L Lb → S L = ∏ b, Sb b (Lb b)) :
    ((linearization R.F (pullΛ R Λ) x).sum fun L q => c q * S L) = ∏ b, (linearization R.F (pullΛ R Λ) (xb b)).sum fun L q => c q * Sb b L := by
  obtain ⟨e, he⟩ := exists_equiv_pieces hface 𝔓.mem_Vb hx
  have hx' : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ 𝒰 := hx ▸ hα.1
  have hxb : ∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) ∈ 𝒰 := fun b => (he b) ▸ (h.isSol_piece hα (e b)).1
  have hs : IsSection R.S.A.P R.F := hF.1.1.1
  have hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by rw [pullΛ_section hR hs Λ hx]; exact hα.2
  exact 𝔤.sum_linearization_eq_prod hF (fun b _ hu => 𝔓.n_f hR hs b hu) (h.isProductAlong 𝔓 hface hx' hxb) (h.nonempty_localLinData hx').some (fun b => (h.nonempty_localLinData (hxb b)).some) hpos c hS

end Pieces

set_option maxHeartbeats 1600000 in
include h hR hF in
/-- **Every solution has a germ of variations together with its pieces for which the branches multiply.** -/
theorem exists_branch_product {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (e : 𝒥 ≃ α.floorPieces), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ (∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) = buildingClass δ (α.piece (e b))) ∧
        ∀ {K : Type} [CommSemiring K] (c : ℚ≥0 →+* K) (S : (R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) → K) (Sb : ∀ b, (R.S.A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb b)}) → K),
          (∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∀ Lb, (∀ b, Lb b ∈ (linearization R.F (pullΛ R Λ) (xb b)).support) → 𝔤.Related L Lb → S L = ∏ b, Sb b (Lb b)) →
            ((linearization R.F (pullΛ R Λ) x).sum fun L q => c q * S L) = ∏ b, (linearization R.F (pullΛ R Λ) (xb b)).sum fun L q => c q * Sb b L := by
  have hs : IsSection R.S.A.P R.F := hF.1.1.1
  obtain ⟨y, hy, hys, -⟩ := h.exists_level hR hF hα hx
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, h1, h2⟩ := exists_faceGerm 𝒜 (ontoCylStatement (𝒜 := 𝒜)) hR hs hys
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld T T.mem).symm)
  have 𝔓 := h2 (((h.solution_iff α).1 hα).1.iso f)
  obtain ⟨e, he⟩ := exists_equiv_pieces h1 𝔓.mem_Vb hx
  exact ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, h1, 𝔓, he, fun c S Sb hS => h.sum_branches_eq_prod hR hF 𝔓 h1 hα hx c hS⟩

end ConsistentPerturbation

end SFT
