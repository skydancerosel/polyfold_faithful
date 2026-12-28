import SFT.Orientation.UnionSecond
import SFT.Orientation.UnionPartition
import SFT.Orientation.UnionVarInjective

/-!
# The components of `B` outside `C₀` are the components of `C₁` outside `C₂`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and §18.3–18.4.

Let `B` be a building with one floor and `C₀`, `C₁` buildings which agree with `B` along embeddings `e₀`, `e₁` whose images cover `B`; let `C₂` agree with `C₁` along `σ`, and let the image of `e₁ ∘ σ` be the intersection of the images of `e₀` and `e₁`.

* `BuildingData.Agree.exists_restIso`: the components of `B` outside `C₀` are isomorphic to those of `C₁` outside `C₂`, over the embedding `e₁`; the punctures and the weights correspond to each other.
* **`CentreSetup.isLooseRestr_of_pairs`**: if `0` at `C₀` and `t₁` at `C₁` are the restrictions of the tangent vector `t` at `B`, then `t`, `t₁` have the relation `CentreSetup.IsLooseRestr`, the hypothesis of `exists_glue_second`.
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

/-! ## 1. The isomorphism of the other components -/

/-- Two embeddings with the same image. -/
theorem exists_iso_of_isEmb {X Y Z : NodedSurface} {ι : Y.S → X.S} {κ : Z.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) (h' : NodedSurface.IsEmb (X := X) (Y := Z) κ) (hr : range ι = range κ)
    (hn : ∀ y y', s(ι y, ι y') ∈ X.nodes ↔ s(y, y') ∈ Y.nodes) (hn' : ∀ y y', s(κ y, κ y') ∈ X.nodes ↔ s(y, y') ∈ Z.nodes) : ∃ ε : Y.Iso Z, ∀ y, κ (ε.φ y) = ι y := by
  choose σ hσ using fun y => (hr ▸ mem_range_self y : ι y ∈ range κ)
  have hs : Surjective σ := fun z => by
    obtain ⟨y, hy⟩ := (hr ▸ mem_range_self z : κ z ∈ range ι)
    exact ⟨y, h'.injective ((hσ y).trans hy)⟩
  exact ⟨(h'.factor h hσ).iso hs fun y y' => by rw [← hn', hσ, hσ, hn], hσ⟩

section Parts

variable {I I₀ I₁ I₂ : Type} [Fintype I] [Fintype I₀] [Fintype I₁] [Fintype I₂] {Y : I → NodalSurface 0} {Y₀ : I₀ → NodalSurface 0} {Y₁ : I₁ → NodalSurface 0} {Y₂ : I₂ → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C₀ : BuildingData H (NodedSurface.sigma Y₀)} {C₁ : BuildingData H (NodedSurface.sigma Y₁)} {C₂ : BuildingData H (NodedSurface.sigma Y₂)}
  {e₀ : (NodedSurface.sigma Y₀).S → (NodedSurface.sigma Y).S} {e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S} {σ : (NodedSurface.sigma Y₂).S → (NodedSurface.sigma Y₁).S}
  (h : BuildingData.Agree e₀ C₀ B 0) (h₁ : BuildingData.Agree e₁ C₁ B 0) (hσ : BuildingData.Agree σ C₂ C₁ 0) (h0 : B.top = 0) (h01 : C₁.top = 0) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hB₁ : C₁.IsBuilding 3 (δ.δ 0).δ)

include h₁ in
/-- **The components of `B` outside `C₀` are those of `C₁` outside `C₂`.** -/
theorem BuildingData.Agree.exists_restIso (hcov : ∀ x, x ∈ range e₀ ∨ x ∈ range e₁) (hint : ∀ y, y ∈ range σ ↔ e₁ y ∈ range e₀) :
    ∃ ε : ((h.parts h0 hB).surf false).Iso ((hσ.parts h01 hB₁).surf false), (∀ z, e₁ ((hσ.parts h01 hB₁).val false (ε.φ z)) = (h.parts h0 hB).val false z) ∧ CompatOn ε ((h.parts h0 hB).sys false) ((hσ.parts h01 hB₁).sys false) := by
  have m1 : ∀ z, (h.parts h0 hB).val false z ∉ range e₀ := fun z => pval_mem (hU := (h.parts h0 hB).closed false) z
  have m2 : ∀ z, (hσ.parts h01 hB₁).val false z ∉ range σ := fun z => pval_mem (hU := (hσ.parts h01 hB₁).closed false) z
  have p1 := isEmb_pval _ ((h.parts h0 hB).closed false)
  have p2 := isEmb_pval _ ((hσ.parts h01 hB₁).closed false)
  obtain ⟨ε, hε⟩ := exists_iso_of_isEmb (Y := (h.parts h0 hB).surf false) (Z := (hσ.parts h01 hB₁).surf false) (ι := (h.parts h0 hB).val false) (κ := fun y => e₁ ((hσ.parts h01 hB₁).val false y)) p1 (h₁.emb.comp p2) (by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨y, hy⟩ := (hcov ((h.parts h0 hB).val false z)).resolve_left (m1 z)
      obtain ⟨z', rfl⟩ := exists_pval (hU := (hσ.parts h01 hB₁).closed false) (y := y) (fun h2 => m1 z (hy ▸ (hint y).1 h2))
      exact ⟨z', hy⟩
    · rintro ⟨z, rfl⟩
      exact exists_pval (hU := (h.parts h0 hB).closed false) fun h2 => m2 z ((hint _).2 h2))
    (fun _ _ => Iff.rfl) (fun _ _ => h₁.nodes _ _)
  have hp : ∀ z, (h.parts h0 hB).val false z ∈ B.punct ↔ (hσ.parts h01 hB₁).val false (ε.φ z) ∈ C₁.punct := fun z => by rw [← h₁.punct, hε]
  refine ⟨ε, hε, hp, fun x y => ?_, fun m x _ => ?_⟩
  · have hn : s(x, y) ∈ ((h.parts h0 hB).surf false).nodes ↔ s(ε.φ x, ε.φ y) ∈ ((hσ.parts h01 hB₁).surf false).nodes := by
      rw [← ε.nodes]
      exact ((Sym2.map.injective ε.φ.injective).mem_set_image (a := s(x, y))).symm
    refine and_congr hn ?_
    change (∀ q ∈ s((h.parts h0 hB).val false x, (h.parts h0 hB).val false y), q ∉ B.punct) ↔ ∀ q ∈ s((hσ.parts h01 hB₁).val false (ε.φ x), (hσ.parts h01 hB₁).val false (ε.φ y)), q ∉ C₁.punct
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    exact and_congr (not_congr (hp x)) (not_congr (hp y))
  · exact congrArg (δ.δ m).δ ((h₁.orbit _).trans (congrArg B.orbit (hε x))).symm

/-- The differential of `e₁` along the isomorphism. -/
theorem _root_.SFT.NodedSurface.IsEmb.tm_restIso {X X₁ : NodedSurface} {W : EndSystem X} {W₁ : EndSystem X₁} {f : X₁.S → X.S} (hf : NodedSurface.IsEmb (X := X) (Y := X₁) f) (𝒰 : W.Partition Bool) (𝒰₁ : W₁.Partition Bool) {ε : (𝒰.surf false).Iso (𝒰₁.surf false)} (hε : ∀ z, f (𝒰₁.val false (ε.φ z)) = 𝒰.val false z) (z) (v : E2) :
    tm X₁ X f (𝒰₁.val false (ε.φ z)) (ε.D z v) = v := by
  have h1 := (hf.comp (isEmb_pval _ (𝒰₁.closed false))).tm_comp (isEmb_iso ε) z v
  have h2 := hf.tm_comp (isEmb_pval _ (𝒰₁.closed false)) (ε.φ z) (ε.D z v)
  rw [tm_pval] at h2
  exact h2.symm.trans (h1.symm.trans ((congrArg (fun φ : (𝒰.surf false).S → X.S => tm (𝒰.surf false) X φ z v) (funext hε)).trans (tm_pval _ _)))

end Parts

/-! ## 2. The values at a part -/

section Rel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- The comparison of two values which are read in different charts. -/
theorem eq_of_tanG {X X₂ : NodedSurface} {W : EndSystem X} {u : X.S → Q} {𝒰 : W.Partition Bool} [∀ i, Fintype (𝒰.sys i).Γ] (𝒜 : Ambient J Φ) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {Ψ : Q → κ → ℝ} {Ψ' : Q → κ' → ℝ} (ℬ : Ambient J Ψ) (ℬ' : Ambient J Ψ')
    {τ : (𝒰.surf true).Iso X₂} {u' : X₂.S → Q} (hu : ∀ z, u (𝒰.val true z) = u' (τ.φ z)) {z : (𝒰.surf true).S} (hz : z ∉ (𝒰.sys true).pts) {g : ℝ × (κ → ℝ)} {g' : ℝ × (κ' → ℝ)} {w w' : ℝ × (ι → ℝ)} {r : ℝ} (hg : g' = tanG τ ℬ ℬ' u' z (g + (r, 0)))
    (hw : 𝒜.aP (Φ (u (𝒰.val true z))) w = w) (h1 : g = tanG (NodedSurface.Iso.refl X) 𝒜 ℬ u (𝒰.val true z) w) (hw' : 𝒜.aP (Φ (u' (τ.φ z))) w' = w') (h2 : g' = tanG (NodedSurface.Iso.refl X₂) 𝒜 ℬ' u' (τ.φ z) w') : w' = w + (r, 0) := by
  have e4 := tanG_shift_trans (W := 𝒰.sys true) (u := fun z => u (𝒰.val true z)) 𝒜 ℬ ℬ' (fun z _ => hu z) hz hw (e₂ := NodedSurface.Iso.refl X) (u₂ := u) (y₂ := 𝒰.val true z) rfl r
  exact tanG_injOn (W := 𝒰.sys true) (u := fun z => u (𝒰.val true z)) (hu := fun z _ => hu z) (𝒜 := 𝒜) (𝒜' := ℬ') (e := τ) hz ((congrArg (fun q => 𝒜.aP (Φ q) w') (hu z)).trans hw') (aP_add_shift 𝒜 _ hw r)
    ((show tanG τ 𝒜 ℬ' u' z w' = g' from h2.symm).trans (hg.trans ((congrArg (fun g => tanG τ ℬ ℬ' u' z (g + (r, 0))) h1).trans e4)))

/-- The comparison of two forms which are read in different charts. -/
theorem form_of_tanG {X X₂ : NodedSurface} {W : EndSystem X} {W₂ : EndSystem X₂} {u : X.S → Q} {𝒰 : W.Partition Bool} [∀ i, Fintype (𝒰.sys i).Γ] (𝒜 : Ambient J Φ) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {Ψ : Q → κ → ℝ} {Ψ' : Q → κ' → ℝ} (ℬ : Ambient J Ψ) (ℬ' : Ambient J Ψ')
    {τ : (𝒰.surf true).Iso X₂} {u' : X₂.S → Q} (hu : ∀ z, u (𝒰.val true z) = u' (τ.φ z)) (hc : CompatOn τ (𝒰.sys true) W₂) {j : X₂.S → X.S} (hj : NodedSurface.IsEmb (X := X) (Y := X₂) j) (hτ : ∀ z, j (τ.φ z) = 𝒰.val true z) (hD : ∀ z t, tm X₂ X j (τ.φ z) (τ.D z t) = t)
    (g : X.S → E2 →L[ℝ] ℝ × (κ → ℝ)) (g' : X₂.S → E2 →L[ℝ] ℝ × (κ' → ℝ)) (f : X.S → E2 →L[ℝ] ℝ × (ι → ℝ)) (f' : X₂.S → E2 →L[ℝ] ℝ × (ι → ℝ)) (hF : ∀ z ∉ (𝒰.sys true).pts, ∀ v, g' (τ.φ z) (τ.D z v) = tanG τ ℬ ℬ' u' z (g (𝒰.val true z) v))
    (hf : ∀ z ∉ W.pts, ∀ v, 𝒜.aP (Φ (u z)) (f z v) = f z v) (h1 : ∀ z ∉ W.pts, ∀ v, g ((NodedSurface.Iso.refl X).φ z) ((NodedSurface.Iso.refl X).D z v) = tanG (NodedSurface.Iso.refl X) 𝒜 ℬ u z (f z v))
    (hf' : ∀ z ∉ W₂.pts, ∀ v, 𝒜.aP (Φ (u' z)) (f' z v) = f' z v) (h2 : ∀ z ∉ W₂.pts, ∀ v, g' ((NodedSurface.Iso.refl X₂).φ z) ((NodedSurface.Iso.refl X₂).D z v) = tanG (NodedSurface.Iso.refl X₂) 𝒜 ℬ' u' z (f' z v)) :
    ∀ y ∉ W₂.pts, ∀ v, f' y v = f (j y) (tm X₂ X j y v) := by
  intro y hy v
  obtain ⟨z, rfl⟩ := τ.φ.surjective y
  have hz : z ∉ (𝒰.sys true).pts := fun h1 => hy ((hc.pts z).1 h1)
  have hz₁ : 𝒰.val true z ∉ W.pts := fun h1 => hz ((pts_restr (𝒰.sat true)).2 h1)
  have hv : τ.D z (tm X₂ X j (τ.φ z) v) = v := hj.tm_injective (τ.φ z) (hD _ _)
  have g1 := hF z hz (tm X₂ X j (τ.φ z) v)
  have g2 := h1 (𝒰.val true z) hz₁ (tm X₂ X j (τ.φ z) v)
  have g3 := h2 (τ.φ z) hy v
  rw [hv] at g1
  rw [NodedSurface.Iso.D_refl] at g2 g3
  have key := eq_of_tanG (r := 0) 𝒜 ℬ ℬ' hu hz (g1.trans (congrArg (tanG τ ℬ ℬ' u' z) (add_zero _).symm)) (hf _ hz₁ _) g2 (hf' _ hy v) g3
  have e := key.trans (add_zero _)
  rw [← hτ z] at e
  exact e

/-- The pull back under the identity. -/
theorem pull_refl_val {X : NodedSurface} (A : Omega01 X.j) (y : X.S) (v : E2) : ((isoHol (NodedSurface.Iso.refl X)).pullΩ A).val y v = A.val y v := by
  have h1 := D_pullΩ (e := NodedSurface.Iso.refl X) A y v
  rw [NodedSurface.Iso.D_refl] at h1
  exact h1

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)} {x' : R.S.A.X.PObj.Level 1} {hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet} (S' : CentreSetup R 𝔉 bp hys') {p' : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x')}
  (𝒜 : Ambient J Φ)

set_option maxHeartbeats 1600000 in
-- the types of the choices are large
/-- The vector `0` has the values `0`. -/
theorem CentreSetup.reads_zero {X₀ : NodedSurface} {W₀ : EndSystem X₀} {u₀ : X₀.S → Q} (e : X₀.Iso S.T.i.X.Srf) : S.Reads (p := p) W₀ 𝒜 u₀ e 0 (fun _ => 0) 0 := by
  obtain ⟨N, -, -, hN⟩ := S.exists_unip_lam p
  have h1 := hN 0
  rw [S.lam_eq_zero p N rfl] at h1
  exact ⟨0, h1, ((congrArg (isoHol e).pullΩ (map_zero S.T.i.X.𝓕.domainVar.A)).trans (map_zero _)).symm, fun z _ => ⟨map_zero _, (map_zero _).trans (map_zero _).symm⟩⟩

variable {S S' 𝒜} {j : S'.T.i.X.Srf.S → S.T.i.X.Srf.S} {h : BuildingData.Agree j S'.T.i.X.B S.T.i.X.B 0} {h0 : S.T.i.X.B.top = 0} {τ : ((h.parts h0 S.T.i.X.hB).surf true).Iso S'.T.i.X.Srf}
  {t : ↥p.T} {t' : ↥p'.T} {k : ↥p.K} {k' : ↥p'.K}

set_option maxHeartbeats 1600000 in
-- the types of the choices are large
/-- **The values and the variations of a pair**, read in the same ambient space. -/
theorem CentreSetup.IsRestrPair.values [∀ i, Fintype ((h.parts h0 S.T.i.X.hB).sys i).Γ] (hr : CentreSetup.IsRestrPair S S' j h h0 τ t t' k k') (hτ : ∀ z, j (τ.φ z) = (h.parts h0 S.T.i.X.hB).val true z) (hcτ : CompatOn τ ((h.parts h0 S.T.i.X.hB).sys true) (endSystem δ S'.T.i.X.hB))
    {φ : S.T.i.X.Srf.S → ℝ × (ι → ℝ)} {A : Omega01 S.T.i.X.Srf.j} (h1 : S.Reads (endSystem δ S.T.i.X.hB) 𝒜 S.T.i.X.B.u (NodedSurface.Iso.refl S.T.i.X.Srf) t φ A)
    {φ' : S'.T.i.X.Srf.S → ℝ × (ι → ℝ)} {A' : Omega01 S'.T.i.X.Srf.j} (h2 : S'.Reads (endSystem δ S'.T.i.X.hB) 𝒜 S'.T.i.X.B.u (NodedSurface.Iso.refl S'.T.i.X.Srf) t' φ' A') :
    (∃ r : ℝ, ∀ y ∉ (endSystem δ S'.T.i.X.hB).pts, φ' y = φ (j y) + (r, 0)) ∧ ∀ y v, tm S'.T.i.X.Srf S.T.i.X.Srf j y (A'.val y v) = A.val (j y) (tm S'.T.i.X.Srf S.T.i.X.Srf j y v) := by
  refine Exists.elim h1 fun w₁ G => Exists.elim h2 fun w₂ G' => Exists.elim (hr.vals w₁ G.1) fun w' K => ?_
  have e : w' = w₂ := K.1.eq S'.𝒪.hasOrbitEnds G'.1
  refine ⟨Exists.elim K.2.1 fun r hr' => ⟨r, fun y hy => ?_⟩, fun y v => ?_⟩
  · refine Exists.elim (τ.φ.surjective y) fun z hz' => ?_
    subst hz'
    have hz : z ∉ ((h.parts h0 S.T.i.X.hB).sys true).pts := fun h1 => hy ((hcτ.pts z).1 h1)
    have hz₁ : (h.parts h0 S.T.i.X.hB).val true z ∉ (endSystem δ S.T.i.X.hB).pts := fun h1 => hz ((pts_restr ((h.parts h0 S.T.i.X.hB).sat true)).2 h1)
    have key := eq_of_tanG (W := endSystem δ S.T.i.X.hB) (u := S.T.i.X.B.u) (u' := S'.T.i.X.B.u) (τ := τ) 𝒜 S.𝒜 S'.𝒜 (h.u_partIso hτ) hz (hr' z hz) (G.2.2 _ hz₁).1 (G.2.2 _ hz₁).2 (G'.2.2 _ hy).1 ((congrArg (fun w : DomX S'.T.i.X S'.𝒜 S'.h => fullEv 0 (isMatched_mapBundle S'.𝒜 S'.h) (S'.D₀.fields S'.𝒜 S'.h) (le_refl 2) (τ.φ z) w.2) e).trans (G'.2.2 _ hy).2)
    exact key.trans (congrArg (fun y => φ y + (r, 0)) (hτ z).symm)
  · have k1 := K.2.2 y v
    have k2 : A'.val y v = (S'.T.i.X.𝓕.domainVar.A w'.1).val y v := (congrArg (fun B : Omega01 S'.T.i.X.Srf.j => B.val y v) (G'.2.1.trans (congrArg (fun w : DomX S'.T.i.X S'.𝒜 S'.h => (isoHol (NodedSurface.Iso.refl S'.T.i.X.Srf)).pullΩ (S'.T.i.X.𝓕.domainVar.A w.1)) e.symm))).trans (pull_refl_val _ y v)
    have k3 : ∀ v, A.val (j y) v = (S.T.i.X.𝓕.domainVar.A w₁.1).val (j y) v := fun v => (congrArg (fun B : Omega01 S.T.i.X.Srf.j => B.val (j y) v) G.2.1).trans (pull_refl_val _ (j y) v)
    exact (congrArg (tm S'.T.i.X.Srf S.T.i.X.Srf j y) k2).trans (k1.trans (k3 _).symm)

set_option maxHeartbeats 1600000 in
-- the types of the choices are large
/-- **The forms of a pair**, read in the same ambient space. -/
theorem CentreSetup.IsRestrPair.form [∀ i, Fintype ((h.parts h0 S.T.i.X.hB).sys i).Γ] (hr : CentreSetup.IsRestrPair S S' j h h0 τ t t' k k') (hτ : ∀ z, j (τ.φ z) = (h.parts h0 S.T.i.X.hB).val true z) (hcτ : CompatOn τ ((h.parts h0 S.T.i.X.hB).sys true) (endSystem δ S'.T.i.X.hB))
    {ζ : ((mapBundle 𝒜 S.h).sp 2 (le_refl 2)) 0} {ζ' : ((mapBundle 𝒜 S'.h).sp 2 (le_refl 2)) 0} (h1 : S.IsReadK 𝒜 S.h (NodedSurface.Iso.refl S.T.i.X.Srf) p k ζ) (h2 : S'.IsReadK 𝒜 S'.h (NodedSurface.Iso.refl S'.T.i.X.Srf) p' k' ζ') :
    ∀ y ∉ (endSystem δ S'.T.i.X.hB).pts, ∀ v, (mapBundle 𝒜 S'.h).ev (le_refl 2) 0 y ζ' v = (mapBundle 𝒜 S.h).ev (le_refl 2) 0 (j y) ζ (tm S'.T.i.X.Srf S.T.i.X.Srf j y v) := by
  have F := hr.forms
  unfold CentreSetup.IsReadK at h1 h2
  exact form_of_tanG (W := endSystem δ S.T.i.X.hB) (W₂ := endSystem δ S'.T.i.X.hB) (u := S.T.i.X.B.u) (u' := S'.T.i.X.B.u) (τ := τ) 𝒜 S.𝒜 S'.𝒜 (h.u_partIso hτ) hcτ h.emb hτ (h.tm_partIso hτ) (fun y => (mapBundle S.𝒜 S.h).ev (le_refl 2) 0 y (readK p (p' := S.T.centrePt S.T.mem hys) (S.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _)) k))
    (fun y => (mapBundle S'.𝒜 S'.h).ev (le_refl 2) 0 y (readK p' (p' := S'.T.centrePt S'.T.mem hys') (S'.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _)) k')) (fun y => (mapBundle 𝒜 S.h).ev (le_refl 2) 0 y ζ) (fun y => (mapBundle 𝒜 S'.h).ev (le_refl 2) 0 y ζ') F
    (fun z hz v => ((mapBundle 𝒜 S.h).ev_mem_forms ζ).1.proj hz v) h1 (fun z hz v => ((mapBundle 𝒜 S'.h).ev_mem_forms ζ').1.proj hz v) h2

/-! ## 3. The relation for the second factors -/

variable {x₁ : R.S.A.X.PObj.Level 1} {hy₁ : R.S.A.X.PObj.levelVal 1 x₁ ∈ R.S.A.X.PObj.smoothSet} {S₁ : CentreSetup R 𝔉 bp hy₁} {p₁ : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x₁)} {e₁ : S₁.T.i.X.Srf.S → S.T.i.X.Srf.S} {h₁ : BuildingData.Agree e₁ S₁.T.i.X.B S.T.i.X.B 0} {τ₁ : ((h₁.parts h0 S.T.i.X.hB).surf true).Iso S₁.T.i.X.Srf}
  {I₂ : Type} [Fintype I₂] {Y₂ : I₂ → NodalSurface 0} {C₂ : BuildingData H (NodedSurface.sigma Y₂)} {σ : (NodedSurface.sigma Y₂).S → S₁.T.i.X.Srf.S} {hσ : BuildingData.Agree σ C₂ S₁.T.i.X.B 0} {h01 : S₁.T.i.X.B.top = 0} {ε : ((h.parts h0 S.T.i.X.hB).surf false).Iso ((hσ.parts h01 S₁.T.i.X.hB).surf false)}

set_option maxHeartbeats 3200000 in
-- the types of the choices are large
/-- **The restrictions `0` and `t₁` of `t`.** The values of `t` on the image of `j` are constant, and so are those of `t₁` on the image of `σ`; on the other components the values and the forms of `t` and `t₁` are the same up to a shift. -/
theorem CentreSetup.isLooseRestr_of_pairs [∀ i, Fintype ((h.parts h0 S.T.i.X.hB).sys i).Γ] [∀ i, Fintype ((h₁.parts h0 S.T.i.X.hB).sys i).Γ] [∀ i, Fintype ((hσ.parts h01 S₁.T.i.X.hB).sys i).Γ] {T : ↥p.T →L[ℝ] ↥p.K} {T₁ : ↥p₁.T →L[ℝ] ↥p₁.K} {t₁ : ↥p₁.T}
    (hr : CentreSetup.IsRestrPair S S' j h h0 τ t (0 : ↥p'.T) k k') (hτ : ∀ z, j (τ.φ z) = (h.parts h0 S.T.i.X.hB).val true z) (hcτ : CompatOn τ ((h.parts h0 S.T.i.X.hB).sys true) (endSystem δ S'.T.i.X.hB))
    (hr₁ : CentreSetup.IsRestrPair S S₁ e₁ h₁ h0 τ₁ t t₁ (T t) (T₁ t₁)) (hτ₁ : ∀ z, e₁ (τ₁.φ z) = (h₁.parts h0 S.T.i.X.hB).val true z) (hcτ₁ : CompatOn τ₁ ((h₁.parts h0 S.T.i.X.hB).sys true) (endSystem δ S₁.T.i.X.hB))
    (hint : ∀ y, y ∈ range σ ↔ e₁ y ∈ range j) (hε : ∀ z, e₁ ((hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ z)) = (h.parts h0 S.T.i.X.hB).val false z) (hcε : CompatOn ε ((h.parts h0 S.T.i.X.hB).sys false) ((hσ.parts h01 S₁.T.i.X.hB).sys false))
    (rd : ∃ φ A, S.Reads (endSystem δ S.T.i.X.hB) 𝒜 S.T.i.X.B.u (NodedSurface.Iso.refl S.T.i.X.Srf) t φ A) (rd₁ : ∃ φ A, S₁.Reads (endSystem δ S₁.T.i.X.hB) 𝒜 S₁.T.i.X.B.u (NodedSurface.Iso.refl S₁.T.i.X.Srf) t₁ φ A)
    (pt : ∀ i, ((h.parts h0 S.T.i.X.hB).surf i).S) (pt₁ : ∀ i, ((hσ.parts h01 S₁.T.i.X.hB).surf i).S) :
    CentreSetup.IsLooseRestr (𝒜 := 𝒜) S (NodedSurface.Iso.refl S.T.i.X.Srf) S.h (h.parts h0 S.T.i.X.hB) S₁ (NodedSurface.Iso.refl S₁.T.i.X.Srf) S₁.h (hσ.parts h01 S₁.T.i.X.hB) ε pt pt₁ T T₁ t t₁ := by
  have hD : ∀ z v, tm S₁.T.i.X.Srf S.T.i.X.Srf e₁ ((hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ z)) (ε.D z v) = v := h₁.emb.tm_restIso (h.parts h0 S.T.i.X.hB) (hσ.parts h01 S₁.T.i.X.hB) hε
  have hz₁ : ∀ i, ∀ z ∉ ((hσ.parts h01 S₁.T.i.X.hB).sys i).pts, (hσ.parts h01 S₁.T.i.X.hB).val i z ∉ (endSystem δ S₁.T.i.X.hB).pts := fun i z hz h1 => hz ((pts_restr ((hσ.parts h01 S₁.T.i.X.hB).sat i)).2 h1)
  have hz₂ : ∀ z ∉ ((h.parts h0 S.T.i.X.hB).sys false).pts, (hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ z) ∉ (endSystem δ S₁.T.i.X.hB).pts := fun z hz => hz₁ false _ fun h1 => hz ((hcε.pts z).2 h1)
  refine Exists.elim rd fun φ rd => Exists.elim rd fun A hA => Exists.elim rd₁ fun φ₁ rd₁ => Exists.elim rd₁ fun A₁ hA₁ => ⟨?_, fun ζ ζ₁ hζ hζ₁ z hz v => ?_⟩
  · have a := hr.values hτ hcτ hA (S'.reads_zero 𝒜 _)
    have b := hr₁.values hτ₁ hcτ₁ hA hA₁
    have mj : ∀ z, (h.parts h0 S.T.i.X.hB).val true z ∈ range j := fun z => pval_mem (hU := (h.parts h0 S.T.i.X.hB).closed true) z
    have mσ : ∀ z, (hσ.parts h01 S₁.T.i.X.hB).val true z ∈ range σ := fun z => pval_mem (hU := (hσ.parts h01 S₁.T.i.X.hB).closed true) z
    have A0 : ∀ x ∈ range j, ∀ v, A.val x v = 0 := fun x hx v => Exists.elim (exists_pval (hU := (h.parts h0 S.T.i.X.hB).closed true) (y := x) hx) fun z hz => by
      have c := a.2 (τ.φ z) (τ.D z v)
      rw [h.tm_partIso hτ z v, hτ z] at c
      exact (congrArg (fun x => A.val x v) hz).symm.trans (c.symm.trans (map_zero _))
    have off₁ : ∀ y ∉ (endSystem δ S₁.T.i.X.hB).pts, e₁ y ∉ (endSystem δ S.T.i.X.hB).pts := fun y hy => Exists.elim (τ₁.φ.surjective y) fun w hw => by
      have c1 : (h₁.parts h0 S.T.i.X.hB).val true w ∉ (endSystem δ S.T.i.X.hB).pts := fun c => hy (hw ▸ (hcτ₁.pts w).1 ((pts_restr ((h₁.parts h0 S.T.i.X.hB).sat true)).2 c))
      rw [← hτ₁ w] at c1
      exact hw ▸ c1
    have φ0 : ∀ r : ℝ, (∀ y ∉ (endSystem δ S'.T.i.X.hB).pts, (0 : ℝ × (ι → ℝ)) = φ (j y) + (r, 0)) → ∀ x ∈ range j, x ∉ (endSystem δ S.T.i.X.hB).pts → φ x = (-r, 0) := fun r ha x hx hx' => Exists.elim (exists_pval (hU := (h.parts h0 S.T.i.X.hB).closed true) (y := x) hx) fun z hz => by
      have c := ha (τ.φ z) fun c => hx' (hz ▸ (pts_restr ((h.parts h0 S.T.i.X.hB).sat true)).1 ((hcτ.pts z).2 c))
      have e : j (τ.φ z) = x := (hτ z).trans hz
      rw [e] at c
      exact (eq_neg_of_add_eq_zero_left c.symm).trans (Prod.ext rfl neg_zero)
    refine Exists.elim a.1 fun r ha => Exists.elim b.1 fun s hb => ⟨φ, A, φ₁, A₁, -r, s, hA, hA₁, ⟨fun z hz => ?_, ?_⟩, ⟨fun z hz => ?_, ?_⟩, fun z hz => ?_, ?_⟩
    · exact φ0 r ha _ (mj z) fun c => hz ((pts_restr ((h.parts h0 S.T.i.X.hB).sat true)).2 c)
    · exact Omega01.ext fun z v => (congrArg (fun L : E2 →L[ℝ] E2 => L v) ((h.parts h0 S.T.i.X.hB).pull_val pt A true z)).trans (A0 _ (mj z) v)
    · refine (hb _ (hz₁ true z hz)).trans ((congrArg (· + (s, 0)) (φ0 r ha _ ((hint _).1 (mσ z)) (off₁ _ (hz₁ true z hz)))).trans ?_)
      exact Prod.ext rfl (add_zero _)
    · refine Omega01.ext fun z v => (congrArg (fun L : E2 →L[ℝ] E2 => L v) ((hσ.parts h01 S₁.T.i.X.hB).pull_val pt₁ A₁ true z)).trans (h₁.emb.tm_injective ((hσ.parts h01 S₁.T.i.X.hB).val true z) ?_)
      exact (b.2 _ v).trans ((A0 _ ((hint _).1 (mσ z)) _).trans (map_zero _).symm)
    · exact (hb _ (hz₂ z hz)).trans (congrArg (fun x => φ x + (s, 0)) (hε z))
    · refine Omega01.ext fun z v => (congrArg (fun L : E2 →L[ℝ] E2 => L v) ((h.parts h0 S.T.i.X.hB).pull_val pt A false z)).trans ?_
      have c1 := D_pullΩ (e := ε) (((hσ.parts h01 S₁.T.i.X.hB).emb pt₁ false).pullΩ A₁) z v
      have c2 := congrArg (fun L : E2 →L[ℝ] E2 => L (ε.D z v)) ((hσ.parts h01 S₁.T.i.X.hB).pull_val pt₁ A₁ false (ε.φ z))
      have c3 := b.2 ((hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ z)) (ε.D z v)
      rw [hD z v, hε z] at c3
      exact ((hD z _).symm.trans ((congrArg (tm S₁.T.i.X.Srf S.T.i.X.Srf e₁ ((hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ z))) (c1.trans c2)).trans c3)).symm
  · exact ((hr₁.form hτ₁ hcτ₁ hζ hζ₁ _ (hz₂ z hz) (ε.D z v)).trans (by rw [hD z v, hε z]))

end Rel

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_restIso", "tm_restIso", "eq_of_tanG", "form_of_tanG", "reads_zero", "values", "form", "isLooseRestr_of_pairs"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
