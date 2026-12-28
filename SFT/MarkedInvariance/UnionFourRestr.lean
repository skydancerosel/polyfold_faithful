import SFT.Orientation.UnionFour

/-!
# The four operators at a union with a common part: the second factor of a restriction

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and §18.3–18.4.

Let `B` be a building with one floor, `e₀ : C₀ → B`, `e₁ : C₁ → B` parts which cover it, and `σ : C₂ → C₁` the part `e₁⁻¹(e₀ C₀)`, without punctures. `UnionFour.lean` has block forms of the operators at `B` over `C₀` and at `C₁` over `C₂`, with an isomorphism `Θ` of the second factors. If the kernels have different dimensions, one needs in addition what `Θ` does with the restrictions of the tangent vectors:

* `exists_glue_second_restr`: `Θ` takes the second component of a vector which vanishes on the part `true` to the second component of its restriction.
* `Orientation.FourBlocksRestr`: the statement `FourBlocks` with this property. `Rel₁` is the restriction from `B` to `C₁`.
* **`CentreSetup.fourBlocksRestr`**: this holds for the linearizations in the charts of `B`, `C₀`, `C₁`, `C₂`.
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

/-! ## 1. The statement -/

/-- **Two block forms with the same second factor**: the operator `S` over `S₀` and the operator `S₁` over `S₂`. `Rel₀`, `Rel₁`, `Rel₂` are the restrictions of the tangent vectors, from `S` to `S₀`, from `S` to `S₁` and from `S₁` to `S₂`. The isomorphism of the second factors is compatible with `Rel₁`. The statement gives every `C` which follows from the block forms. -/
def Orientation.FourBlocksRestr {E K E₀ K₀ E₁ K₁ E₂ K₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup K₀] [NormedSpace ℝ K₀] [CompleteSpace K₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [CompleteSpace K₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [CompleteSpace K₂]
    (S : FredholmOp E K) (r : Or S) (S₀ : FredholmOp E₀ K₀) (r₀ : Or S₀) (S₁ : FredholmOp E₁ K₁) (r₁ : Or S₁) (S₂ : FredholmOp E₂ K₂) (r₂ : Or S₂) (Rel₀ : E → E₀ → Prop) (Rel₁ : E → E₁ → Prop) (Rel₂ : E₁ → E₂ → Prop) (n : ℕ) : Prop :=
  ∀ C : Prop, (∀ (Z₁ G₁ Y₁ H₁ Z₀ G₀ Y₂ H₂ : Type) [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [CompleteSpace Z₀] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    (T₁ : FredholmOp Z₁ G₁) (T₀ : FredholmOp Z₀ G₀) (P₁ : FredholmOp Y₁ H₁) (q₁ : Or P₁) (P₂ : FredholmOp Y₂ H₂) (q₂ : Or P₂) (A : E ≃L[ℝ] Z₁ × Y₁) (Γ : K ≃L[ℝ] G₁ × H₁) (a₁ : E₀ ≃L[ℝ] Z₁) (g₁ : K₀ ≃L[ℝ] G₁) (s : ℕ)
    (A₂ : E₁ ≃L[ℝ] Z₀ × Y₂) (Γ₂ : K₁ ≃L[ℝ] G₀ × H₂) (a₀ : E₂ ≃L[ℝ] Z₀) (g₀ : K₂ ≃L[ℝ] G₀) (s' : ℕ) (Θ : Y₁ ≃L[ℝ] Y₂) (Λ : H₁ ≃L[ℝ] H₂) (k : Orientation.Near Θ Λ P₁ P₂),
    Orientation.IsSplit S r S₀ r₀ T₁ P₁ q₁ A Γ a₁ g₁ s → Orientation.IsSplit S₁ r₁ S₂ r₂ T₀ P₂ q₂ A₂ Γ₂ a₀ g₀ s' → s = n → s' = 0 → (∀ t t', Rel₀ t t' → a₁ t' = (A t).1) → (∀ t t', Rel₂ t t' → a₀ t' = (A₂ t).1) → glue k q₁ = q₂ →
    (∀ t t', (A t).1 = 0 → (A₂ t').1 = 0 → (A₂ t').2 = Θ (A t).2 → (Γ₂ (S₁.1 t')).2 = Λ (Γ (S.1 t)).2) → (∀ t t₁, Rel₀ t 0 → Rel₁ t t₁ → Rel₂ t₁ 0 → (A₂ t₁).2 = Θ (A t).2) → C) → C

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 2. The second factors -/

section Main

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)} {X₀ : NodedSurface} {W₀ : EndSystem X₀} {𝒜 : Ambient J Φ} {u₀ : X₀.S → Q} (e : X₀.Iso S.T.i.X.Srf) [Fintype W₀.Γ] [DecidableEq W₀.Γ] {a₀ : X₀.S → ℝ} {h₀ : W₀.IsSmoothCylMap J.Jtilde a₀ u₀}
  {𝒰 : W₀.Partition Bool} [∀ i, Fintype (𝒰.sys i).Γ]
  -- the second building
  {x₁ : R.S.A.X.PObj.Level 1} {hy₁ : R.S.A.X.PObj.levelVal 1 x₁ ∈ R.S.A.X.PObj.smoothSet} (S₁ : CentreSetup R 𝔉 bp hy₁)
  {p₁ : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x₁)} {Y₀ : NodedSurface} {W₁ : EndSystem Y₀} {u₁ : Y₀.S → Q} (e₁ : Y₀.Iso S₁.T.i.X.Srf) [Fintype W₁.Γ] [DecidableEq W₁.Γ] {a₁ : Y₀.S → ℝ} {h₁ : W₁.IsSmoothCylMap J.Jtilde a₁ u₁}
  {𝒰₁ : W₁.Partition Bool} [∀ i, Fintype (𝒰₁.sys i).Γ]
  -- the isomorphism of the parts `false`
  {ε : (𝒰.surf false).Iso (𝒰₁.surf false)}

variable {S S₁ e e₁}
variable (hc : CompatOn ε (𝒰.sys false) (𝒰₁.sys false)) {c : (𝒰.surf false).S → ℝ} (hl : IsLocallyConstant c) (ha : ∀ y ∉ (𝒰.sys false).pts, a₀ (𝒰.val false y) = a₁ (𝒰₁.val false (ε.φ y)) + c y) (hu : ∀ y ∉ (𝒰.sys false).pts, u₀ (𝒰.val false y) = u₁ (𝒰₁.val false (ε.φ y)))

set_option maxHeartbeats 4000000 in
include hc hl ha hu in
/-- **The second factors of two block forms** with isomorphic parts `false` are the same, with their orientations; the isomorphism is compatible with the restrictions of the vectors which vanish on the parts `true`. -/
theorem exists_glue_second_restr {D₀ : PunctChoice W₀ J a₀ u₀} (U : UnionData 𝒜 h₀ D₀ 𝒰 (e.φ ⁻¹' S.T.i.X.B.special)) (hW : W₀.pts ⊆ e.φ ⁻¹' S.T.i.X.B.special) {D₁ : PunctChoice W₁ J a₁ u₁} (U₁ : UnionData 𝒜 h₁ D₁ 𝒰₁ (e₁.φ ⁻¹' S₁.T.i.X.B.special)) (hW₁ : W₁.pts ⊆ e₁.φ ⁻¹' S₁.T.i.X.B.special)
    (hZZ : ∀ y, e₁.φ (𝒰₁.val false (ε.φ y)) ∈ S₁.T.i.X.B.special ↔ e.φ (𝒰.val false y) ∈ S.T.i.X.B.special) {𝒪 : OrbitData W₀ J a₀ u₀} (hU : 𝒪.Uses 𝔉 0) {𝒪₁ : OrbitData W₁ J a₁ u₁} (hU₁ : 𝒪₁.Uses 𝔉 0)
    {l : List (𝒰.sys false).Γ} (hn : l.Nodup) (hn' : ∀ x, x ∈ l) {l' : List (𝒰₁.sys false).Γ} (el : l' = l.map (along_map hc 𝒜 hl ha hu (𝒰.restr_map h₀ false) (𝒰₁.restr_map h₁ false)).pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l')
    (hϑ : ∀ x, Angle ((𝒰.orbits 𝒪 false).φ x) (ε.chart ((𝒰₁.orbits 𝒪₁ false).φ ((along_map hc 𝒜 hl ha hu (𝒰.restr_map h₀ false) (𝒰₁.restr_map h₁ false)).pt x))) 0)
    {T : ↥p.T →L[ℝ] ↥p.K} {T₁ : ↥p₁.T →L[ℝ] ↥p₁.K}
    {A : ↥p.T ≃L[ℝ] U.LT × U.X₁} {Γ : ↥p.K ≃L[ℝ] ((mapBundle 𝒜 (𝒰.restr_map h₀ true)).sp 2 (le_refl 2)) 0 × ((mapBundle 𝒜 (𝒰.restr_map h₀ false)).sp 2 (le_refl 2)) 0}
    (b₁ : ∀ (t : ↥p.T) φ A', S.Reads W₀ 𝒜 u₀ e t φ A' → ∃ r, ∀ i, VarRel Φ (𝒰.sys i).pts (fun y => a₀ (𝒰.val i y)) (fun y => u₀ (𝒰.val i y)) (𝒰.val i ⁻¹' (e.φ ⁻¹' S.T.i.X.B.special)) (U.vals i (U.qP 𝒪 hW (A t) i)) ((U.part i).A (U.qP 𝒪 hW (A t) i).1) (fun y => φ (𝒰.val i y)) ((𝒰.emb U.p i).pullΩ A') r)
    (b₂ : ∀ k, S.IsReadK 𝒜 h₀ e p k ((isSplit_map 𝒜 h₀ 𝒰).formU (le_refl 2) 0 (Γ k)))
    {A₁ : ↥p₁.T ≃L[ℝ] U₁.LT × U₁.X₁} {Γ₁ : ↥p₁.K ≃L[ℝ] ((mapBundle 𝒜 (𝒰₁.restr_map h₁ true)).sp 2 (le_refl 2)) 0 × ((mapBundle 𝒜 (𝒰₁.restr_map h₁ false)).sp 2 (le_refl 2)) 0}
    (b₁' : ∀ (t : ↥p₁.T) φ A', S₁.Reads W₁ 𝒜 u₁ e₁ t φ A' → ∃ r, ∀ i, VarRel Φ (𝒰₁.sys i).pts (fun y => a₁ (𝒰₁.val i y)) (fun y => u₁ (𝒰₁.val i y)) (𝒰₁.val i ⁻¹' (e₁.φ ⁻¹' S₁.T.i.X.B.special)) (U₁.vals i (U₁.qP 𝒪₁ hW₁ (A₁ t) i)) ((U₁.part i).A (U₁.qP 𝒪₁ hW₁ (A₁ t) i).1) (fun y => φ (𝒰₁.val i y)) ((𝒰₁.emb U₁.p i).pullΩ A') r)
    (b₂' : ∀ k, S₁.IsReadK 𝒜 h₁ e₁ p₁ k ((isSplit_map 𝒜 h₁ 𝒰₁).formU (le_refl 2) 0 (Γ₁ k)))
    (hcor : ∀ t, (A t).1 = 0 → ∃ t₁, (A₁ t₁).1 = 0 ∧ CentreSetup.IsLooseRestr (𝒜 := 𝒜) S e h₀ 𝒰 S₁ e₁ h₁ 𝒰₁ ε U.p U₁.p T T₁ t t₁) :
    ∃ (Θ : U.X₁ ≃L[ℝ] U₁.X₁) (Λ : ((mapBundle 𝒜 (𝒰.restr_map h₀ false)).sp 2 (le_refl 2)) 0 ≃L[ℝ] ((mapBundle 𝒜 (𝒰₁.restr_map h₁ false)).sp 2 (le_refl 2)) 0) (k : Orientation.Near Θ Λ (U.opF 𝒪 hW) (U₁.opF 𝒪₁ hW₁)),
      glue k (partOr (𝒪 := 𝒪) 𝒜 h₀ D₀ (le_refl 2) 0 𝒰 U.p U.𝒱 U.κ U.hκ (U.pts_subset hW) U.𝒦 U.ht U.c₁ (mapOr 𝒜 (𝒰.restr_map h₀ false) (le_refl 2) (hU.part false) hn hn')) =
        partOr (𝒪 := 𝒪₁) 𝒜 h₁ D₁ (le_refl 2) 0 𝒰₁ U₁.p U₁.𝒱 U₁.κ U₁.hκ (U₁.pts_subset hW₁) U₁.𝒦 U₁.ht U₁.c₁ (mapOr 𝒜 (𝒰₁.restr_map h₁ false) (le_refl 2) (hU₁.part false) hm hm') ∧
      (∀ t t', (A t).1 = 0 → (A₁ t').1 = 0 → (A₁ t').2 = Θ (A t).2 → (Γ₁ (T₁ t')).2 = Λ (Γ (T t)).2) ∧
      ∀ t t₁, (A t).1 = 0 → (A₁ t₁).1 = 0 → CentreSetup.IsLooseRestr (𝒜 := 𝒜) S e h₀ 𝒰 S₁ e₁ h₁ 𝒰₁ ε U.p U₁.p T T₁ t t₁ → (A₁ t₁).2 = Θ (A t).2 := by
  have H := exists_glue_partOr (m := 0) (hℓ := le_refl 2) 𝒜 h₀ D₀ hU 𝒰 U.p U.𝒱 U.κ U.hκ (U.pts_subset hW) U.𝒦 h₁ D₁ hU₁ 𝒰₁ U₁.p U₁.𝒱 U₁.κ U₁.hκ (U₁.pts_subset hW₁) U₁.𝒦 ε hc hl ha hu U.c₁ U₁.c₁ U.ht U₁.ht (fun _ _ => notMem_empty _) (fun _ _ => notMem_empty _)
    (S.T.i.X.hB.finite_special.preimage e.φ.injective.injOn) (S₁.T.i.X.hB.finite_special.preimage e₁.φ.injective.injOn) hW hW₁ hZZ rfl rfl U.notMem U₁.notMem U.hol U₁.hol hn hn' el hm hm' hϑ
  refine Exists.elim H fun Θ G => ?_
  refine Exists.elim G fun Λ G => ?_
  refine Exists.elim G fun k G => ?_
  have hx : ∀ t t₁, (A t).1 = 0 → (A₁ t₁).1 = 0 → CentreSetup.IsLooseRestr (𝒜 := 𝒜) S e h₀ 𝒰 S₁ e₁ h₁ 𝒰₁ ε U.p U₁.p T T₁ t t₁ → U₁.c₁.incl (Θ (A t).2) = U₁.c₁.incl (A₁ t₁).2 := fun t t₁ h1 h1' hc₁ => by
    refine Exists.elim hc₁.1 fun φ N => Exists.elim N fun B N => Exists.elim N fun φ₁ N => Exists.elim N fun B₁ N => Exists.elim N fun r₀ N => Exists.elim N fun s N => ?_
    refine Exists.elim (b₁ t φ B N.1) fun r hr => Exists.elim (b₁' t₁ φ₁ B₁ N.2.1) fun r₁ hr₁ => ?_
    have e1 : r = r₀ := U.shift_true 𝒪 hW (A t) h1 (hr true) N.2.2.1.1 N.2.2.1.2
    have e2 : r₁ = r₀ + s := U₁.shift_true 𝒪₁ hW₁ (A₁ t₁) h1' (hr₁ true) N.2.2.2.1.1 N.2.2.2.1.2
    have : Nonempty (𝒰.surf false).S := ⟨U.p false⟩
    have h4 := isRelatedStrict_of_varRel (Z₀ := 𝒰.val false ⁻¹' (e.φ ⁻¹' S.T.i.X.B.special)) (Z₀' := 𝒰₁.val false ⁻¹' (e₁.φ ⁻¹' S₁.T.i.X.B.special)) (𝒱 := U.part false) (𝒱' := U₁.part false) hc hl ha hu (𝒰.restr_map h₀ false) (𝒰₁.restr_map h₁ false) (Set.ext fun y => hZZ y) (hr false) (hr₁ false) (fun y hy => (N.2.2.2.2.1 y hy).trans (by rw [e1, e2, add_sub_cancel_left])) N.2.2.2.2.2
    exact strict_eq_part (Z₀ := e.φ ⁻¹' S.T.i.X.B.special) h₀ D₀ 𝒰 (U.part false) h₁ D₁ 𝒰₁ U.p U₁.p (U₁.part false) U₁.𝒦 hc hl ha hu 𝒪₁ U₁.ht (fun _ _ => notMem_empty _) (S₁.T.i.X.hB.finite_special.preimage e₁.φ.injective.injOn) hW₁ hZZ rfl U₁.hol (U₁.c₁.e_incl _) (U₁.c₁.e_incl _) (G.1 (A t).2) h4
  refine ⟨Θ, Λ, k, G.2.2, fun t t' h1 h2 h3 => ?_, fun t t₁ h1 h1' hc₁ => (U₁.c₁.incl_injective (hx t t₁ h1 h1' hc₁)).symm⟩
  refine Exists.elim (hcor t h1) fun t₁ hc₁ => ?_
  have ht : t₁ = t' := A₁.injective (Prod.ext (hc₁.1.trans h2.symm) ((U₁.c₁.incl_injective (hx t t₁ h1 hc₁.1 hc₁.2)).symm.trans h3.symm))
  refine (congrArg (fun q => (Γ₁ (T₁ q)).2) ht).symm.trans (BunMap.ev_ext (B := mapBundle 𝒜 (𝒰₁.restr_map h₁ false)) fun y' hy' v' => ?_)
  have key : ∀ y ∉ (𝒰.sys false).pts, ∀ v, (mapBundle 𝒜 (𝒰₁.restr_map h₁ false)).ev (le_refl 2) 0 (ε.φ y) (Γ₁ (T₁ t₁)).2 (ε.D y v) = (mapBundle 𝒜 (𝒰₁.restr_map h₁ false)).ev (le_refl 2) 0 (ε.φ y) (Λ (Γ (T t)).2) (ε.D y v) := fun y hy v => by
    have h5 := hc₁.2.2 _ _ (b₂ (T t)) (b₂' (T₁ t₁)) y hy v
    have h6 := congrArg (fun L : E2 →L[ℝ] ℝ × (ι → ℝ) => L (ε.D y v)) (ev_formU (isSplit_map 𝒜 h₁ 𝒰₁) (le_refl 2) 0 (Γ₁ (T₁ t₁)) (ε.φ y))
    have h7 := congrArg (fun L : E2 →L[ℝ] ℝ × (ι → ℝ) => L v) (ev_formU (isSplit_map 𝒜 h₀ 𝒰) (le_refl 2) 0 (Γ (T t)) y)
    have h8 := (G.2.1 (Γ (T t)).2 y hy v).trans (tanG_self 𝒜 𝒜 (W := 𝒰.sys false) (u := fun y => u₀ (𝒰.val false y)) hu hy (BunMap.ev_P (B := mapBundle 𝒜 (𝒰.restr_map h₀ false)) (Γ (T t)).2 hy v))
    exact (h6.symm.trans (h5.trans h7)).trans h8.symm
  have h9 := key (ε.φ.symm y') (fun h => hy' (by have := (hc.pts _).1 h; rwa [ε.φ.apply_symm_apply] at this))
  rw [ε.φ.apply_symm_apply] at h9
  refine Exists.elim ((LinearMap.injective_iff_surjective (f := (ε.D (ε.φ.symm y') : E2 →ₗ[ℝ] E2))).1 (ε.D_injective _) v') fun v hv => ?_
  exact hv ▸ h9 v

end Main

/-! ## 3. Two block forms with isomorphic second parts -/

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)} {X₀ : NodedSurface} {W₀ : EndSystem X₀} {𝒜 : Ambient J Φ} {u₀ : X₀.S → Q} (e : X₀.Iso S.T.i.X.Srf) [Fintype W₀.Γ] [DecidableEq W₀.Γ] {a₀ : X₀.S → ℝ} {h₀ : W₀.IsSmoothCylMap J.Jtilde a₀ u₀}
  {𝒰 : W₀.Partition Bool} [iF : ∀ i, Fintype (𝒰.sys i).Γ]
  -- the second building
  {x₁ : R.S.A.X.PObj.Level 1} {hy₁ : R.S.A.X.PObj.levelVal 1 x₁ ∈ R.S.A.X.PObj.smoothSet} (S₁ : CentreSetup R 𝔉 bp hy₁)
  {p₁ : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x₁)} {Y₀ : NodedSurface} {W₁ : EndSystem Y₀} {u₁ : Y₀.S → Q} (e₁ : Y₀.Iso S₁.T.i.X.Srf) [Fintype W₁.Γ] [DecidableEq W₁.Γ] {a₁ : Y₀.S → ℝ} {h₁ : W₁.IsSmoothCylMap J.Jtilde a₁ u₁}
  {𝒰₁ : W₁.Partition Bool} [iF₁ : ∀ i, Fintype (𝒰₁.sys i).Γ]
  -- the isomorphism of the parts `false`
  {ε : (𝒰.surf false).Iso (𝒰₁.surf false)}

  -- the parts `true`
  {x₀ : R.S.A.X.PObj.Level 1} {hy₀ : R.S.A.X.PObj.levelVal 1 x₀ ∈ R.S.A.X.PObj.smoothSet} {S₀ : CentreSetup R 𝔉 bp hy₀} {p₀ : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x₀)}
  {x₂ : R.S.A.X.PObj.Level 1} {hy₂ : R.S.A.X.PObj.levelVal 1 x₂ ∈ R.S.A.X.PObj.smoothSet} {S₂ : CentreSetup R 𝔉 bp hy₂} {p₂ : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x₂)}

variable {S S₁ e e₁}
set_option maxHeartbeats 4000000 in
/-- **Two block forms with isomorphic parts `false`**, the second one without a sign. -/
theorem fourBlocksRestr_of_blockForms (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {D₀ : PunctChoice W₀ J a₀ u₀} {U : UnionData 𝒜 h₀ D₀ 𝒰 (e.φ ⁻¹' S.T.i.X.B.special)} {hW : W₀.pts ⊆ e.φ ⁻¹' S.T.i.X.B.special} {D₁ : PunctChoice W₁ J a₁ u₁} {U₁ : UnionData 𝒜 h₁ D₁ 𝒰₁ (e₁.φ ⁻¹' S₁.T.i.X.B.special)} {hW₁ : W₁.pts ⊆ e₁.φ ⁻¹' S₁.T.i.X.B.special}
    {𝒪 : OrbitData W₀ J a₀ u₀} {hU : 𝒪.Uses 𝔉 0} {𝒪₁ : OrbitData W₁ J a₁ u₁} {hU₁ : 𝒪₁.Uses 𝔉 0}
    {l : List (𝒰.sys false).Γ} {hn : l.Nodup} {hn' : ∀ x, x ∈ l} {l' : List (𝒰₁.sys false).Γ} {hm : l'.Nodup} {hm' : ∀ x, x ∈ l'}
    {T : ↥p.T →L[ℝ] ↥p.K} {hT : T ∈ p.linSet R.F} {T₀ : ↥p₀.T →L[ℝ] ↥p₀.K} {hT₀ : T₀ ∈ p₀.linSet R.F} {T₁ : ↥p₁.T →L[ℝ] ↥p₁.K} {hT₁ : T₁ ∈ p₁.linSet R.F} {T₂ : ↥p₂.T →L[ℝ] ↥p₂.K} {hT₂ : T₂ ∈ p₂.linSet R.F}
    {Rel₀ : ↥p.T → ↥p₀.T → Prop} {Rel₁ : ↥p.T → ↥p₁.T → Prop} {Rel₂ : ↥p₁.T → ↥p₂.T → Prop} {l₀ : List W₀.Γ} {lA : List (𝒰.sys true).Γ} {l₀' : List W₁.Γ} {lA' : List (𝒰₁.sys true).Γ}
    {A : ↥p.T ≃L[ℝ] U.LT × U.X₁} {Γ : ↥p.K ≃L[ℝ] ((mapBundle 𝒜 (𝒰.restr_map h₀ true)).sp 2 (le_refl 2)) 0 × ((mapBundle 𝒜 (𝒰.restr_map h₀ false)).sp 2 (le_refl 2)) 0} {A₁ : ↥p₁.T ≃L[ℝ] U₁.LT × U₁.X₁} {Γ₁ : ↥p₁.K ≃L[ℝ] ((mapBundle 𝒜 (𝒰₁.restr_map h₁ true)).sp 2 (le_refl 2)) 0 × ((mapBundle 𝒜 (𝒰₁.restr_map h₁ false)).sp 2 (le_refl 2)) 0}
    {a : ↥p₀.T ≃L[ℝ] U.LT} {g : ↥p₀.K ≃L[ℝ] ((mapBundle 𝒜 (𝒰.restr_map h₀ true)).sp 2 (le_refl 2)) 0} {a' : ↥p₂.T ≃L[ℝ] U₁.LT} {g' : ↥p₂.K ≃L[ℝ] ((mapBundle 𝒜 (𝒰₁.restr_map h₁ true)).sp 2 (le_refl 2)) 0}
    (B₀ : CentreSetup.IsBlockForm (S := S) (S' := S₀) (e := e) (h₀ := h₀) (𝒰 := 𝒰) hd hF hsec hT hT₀ U hW Rel₀ hU l₀ lA hn hn' A Γ a g) (B₁ : CentreSetup.IsBlockForm (S := S₁) (S' := S₂) (e := e₁) (h₀ := h₁) (𝒰 := 𝒰₁) hd hF hsec hT₁ hT₂ U₁ hW₁ Rel₂ hU₁ l₀' lA' hm hm' A₁ Γ₁ a' g')
    (hc : CompatOn ε (𝒰.sys false) (𝒰₁.sys false)) {c : (𝒰.surf false).S → ℝ} (hl : IsLocallyConstant c) (ha : ∀ y ∉ (𝒰.sys false).pts, a₀ (𝒰.val false y) = a₁ (𝒰₁.val false (ε.φ y)) + c y) (hu : ∀ y ∉ (𝒰.sys false).pts, u₀ (𝒰.val false y) = u₁ (𝒰₁.val false (ε.φ y)))
    (hZZ : ∀ y, e₁.φ (𝒰₁.val false (ε.φ y)) ∈ S₁.T.i.X.B.special ↔ e.φ (𝒰.val false y) ∈ S.T.i.X.B.special)
    (el : l' = l.map (along_map hc 𝒜 hl ha hu (𝒰.restr_map h₀ false) (𝒰₁.restr_map h₁ false)).pt)
    (hϑ : ∀ x, Angle ((𝒰.orbits 𝒪 false).φ x) (ε.chart ((𝒰₁.orbits 𝒪₁ false).φ ((along_map hc 𝒜 hl ha hu (𝒰.restr_map h₀ false) (𝒰₁.restr_map h₁ false)).pt x))) 0)
    (tot₀ : ∀ t, ∃ t', Rel₀ t t') (hcor : ∀ t, Rel₀ t 0 → ∃ t₁, Rel₁ t t₁ ∧ Rel₂ t₁ 0) (hlo : ∀ t t₁, Rel₀ t 0 → Rel₁ t t₁ → CentreSetup.IsLooseRestr (𝒜 := 𝒜) S e h₀ 𝒰 S₁ e₁ h₁ 𝒰₁ ε U.p U₁.p T T₁ t t₁)
    {m : ℕ} (es : (Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ (lA.map (Partition.IsSplit.pt 𝒰 true) ++ l.map (Partition.IsSplit.pt 𝒰 false))).val = m) (es' : (Weyl.koszulExp (ptPr 𝒪₁ 𝔉) l₀' (lA'.map (Partition.IsSplit.pt 𝒰₁ true) ++ l'.map (Partition.IsSplit.pt 𝒰₁ false))).val = 0) :
    Orientation.FourBlocksRestr (ptOpr hF.2 p hT) (readOr hF.2 hys (S.or hd hF hsec) hT) (ptOpr hF.2 p₀ hT₀) (readOr hF.2 hy₀ (S₀.or hd hF hsec) hT₀) (ptOpr hF.2 p₁ hT₁) (readOr hF.2 hy₁ (S₁.or hd hF hsec) hT₁) (ptOpr hF.2 p₂ hT₂) (readOr hF.2 hy₂ (S₂.or hd hF hsec) hT₂) Rel₀ Rel₁ Rel₂ m := by
  have hc₂ : ∀ t, (A t).1 = 0 → ∃ t₁, (A₁ t₁).1 = 0 ∧ CentreSetup.IsLooseRestr (𝒜 := 𝒜) S e h₀ 𝒰 S₁ e₁ h₁ 𝒰₁ ε U.p U₁.p T T₁ t t₁ := fun t ht =>
    Exists.elim (tot₀ t) fun t₀ hr₀ => by
      have z0 : t₀ = 0 := a.injective ((B₀.2.1 t t₀ hr₀).trans (ht.trans (map_zero a).symm))
      subst z0
      exact Exists.elim (hcor t hr₀) fun t₁ G => ⟨t₁, (B₁.2.1 t₁ 0 G.2).symm.trans (map_zero a'), hlo t t₁ hr₀ G.1⟩
  have G := exists_glue_second_restr hc hl ha hu U hW U₁ hW₁ hZZ hU hU₁ hn hn' el hm hm' hϑ B₀.2.2.2.1 B₀.2.2.2.2 B₁.2.2.2.1 B₁.2.2.2.2 hc₂
  refine Exists.elim G fun Θ G => ?_
  refine Exists.elim G fun Λ G => ?_
  refine Exists.elim G fun k G => ?_
  intro C K
  exact K _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Γ a g _ A₁ Γ₁ a' g' _ Θ Λ k B₀.1 B₁.1 es es' B₀.2.1 B₁.2.1 G.1 G.2.1 fun t t₁ h₀ h₁ h₂ => G.2.2 t t₁ ((B₀.2.1 t 0 h₀).symm.trans (map_zero a)) ((B₁.2.1 t₁ 0 h₂).symm.trans (map_zero a')) (hlo t t₁ h₀ h₁)

end General

/-! ## 4. The four operators -/

section Four

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys) {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)}
  {x₀ : R.S.A.X.PObj.Level 1} {hy₀ : R.S.A.X.PObj.levelVal 1 x₀ ∈ R.S.A.X.PObj.smoothSet} (S₀ : CentreSetup R 𝔉 bp hy₀) {p₀ : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x₀)}
  {x₁ : R.S.A.X.PObj.Level 1} {hy₁ : R.S.A.X.PObj.levelVal 1 x₁ ∈ R.S.A.X.PObj.smoothSet} (S₁ : CentreSetup R 𝔉 bp hy₁) {p₁ : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x₁)}
  {x₂ : R.S.A.X.PObj.Level 1} {hy₂ : R.S.A.X.PObj.levelVal 1 x₂ ∈ R.S.A.X.PObj.smoothSet} (S₂ : CentreSetup R 𝔉 bp hy₂) {p₂ : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x₂)}
  {e₀ : S₀.T.i.X.Srf.S → S.T.i.X.Srf.S} {e₁ : S₁.T.i.X.Srf.S → S.T.i.X.Srf.S} {σ : S₂.T.i.X.Srf.S → S₁.T.i.X.Srf.S}
  {h : BuildingData.Agree e₀ S₀.T.i.X.B S.T.i.X.B 0} {h₁ : BuildingData.Agree e₁ S₁.T.i.X.B S.T.i.X.B 0} {hσ : BuildingData.Agree σ S₂.T.i.X.B S₁.T.i.X.B 0} {h0 : S.T.i.X.B.top = 0} {h01 : S₁.T.i.X.B.top = 0}
  {τ : ((h.parts h0 S.T.i.X.hB).surf true).Iso S₀.T.i.X.Srf} {τ₁ : ((h₁.parts h0 S.T.i.X.hB).surf true).Iso S₁.T.i.X.Srf} {τ₂ : ((hσ.parts h01 S₁.T.i.X.hB).surf true).Iso S₂.T.i.X.Srf}

set_option maxHeartbeats 4000000 in
-- the types of the choices are large
/-- The four operators, if `C₀` is not the whole building; `ε` is the isomorphism of the other components. -/
theorem CentreSetup.fourBlocksRestr_aux [f₀ : ∀ i, Fintype ((h.parts h0 S.T.i.X.hB).sys i).Γ] [∀ i, Fintype ((h₁.parts h0 S.T.i.X.hB).sys i).Γ] [f₂ : ∀ i, Fintype ((hσ.parts h01 S₁.T.i.X.hB).sys i).Γ] {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
    (hcy : ∀ z, ¬ S.T.i.X.B.IsTrivialCyl z) (hcy₀ : ∀ z, ¬ S₀.T.i.X.B.IsTrivialCyl z) (hcy₁ : ∀ z, ¬ S₁.T.i.X.B.IsTrivialCyl z) (hcy₂ : ∀ z, ¬ S₂.T.i.X.B.IsTrivialCyl z) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F) {T₀ : ↥p₀.T →L[ℝ] ↥p₀.K} (hT₀ : T₀ ∈ p₀.linSet R.F) {T₁ : ↥p₁.T →L[ℝ] ↥p₁.K} (hT₁ : T₁ ∈ p₁.linSet R.F) {T₂ : ↥p₂.T →L[ℝ] ↥p₂.K} (hT₂ : T₂ ∈ p₂.linSet R.F)
    (hτ : ∀ z, e₀ (τ.φ z) = (h.parts h0 S.T.i.X.hB).val true z) (hcτ : CompatOn τ ((h.parts h0 S.T.i.X.hB).sys true) (endSystem δ S₀.T.i.X.hB)) (hτ₁ : ∀ z, e₁ (τ₁.φ z) = (h₁.parts h0 S.T.i.X.hB).val true z) (hcτ₁ : CompatOn τ₁ ((h₁.parts h0 S.T.i.X.hB).sys true) (endSystem δ S₁.T.i.X.hB))
    (hτ₂ : ∀ z, σ (τ₂.φ z) = (hσ.parts h01 S₁.T.i.X.hB).val true z) (hcτ₂ : CompatOn τ₂ ((hσ.parts h01 S₁.T.i.X.hB).sys true) (endSystem δ S₂.T.i.X.hB))
    {Rel₀ : ↥p.T → ↥p₀.T → Prop} {Rel₁ : ↥p.T → ↥p₁.T → Prop} {Rel₂ : ↥p₁.T → ↥p₂.T → Prop} (tot₀ : ∀ t, ∃ t', Rel₀ t t') (tot₂ : ∀ t, ∃ t', Rel₂ t t')
    (r₀ : ∀ t t', Rel₀ t t' → CentreSetup.IsRestrPair S S₀ e₀ h h0 τ t t' (T t) (T₀ t')) (r₁ : ∀ t t', Rel₁ t t' → CentreSetup.IsRestrPair S S₁ e₁ h₁ h0 τ₁ t t' (T t) (T₁ t')) (r₂ : ∀ t t', Rel₂ t t' → CentreSetup.IsRestrPair S₁ S₂ σ hσ h01 τ₂ t t' (T₁ t) (T₂ t'))
    (hcor : ∀ t, Rel₀ t 0 → ∃ t₁, Rel₁ t t₁ ∧ Rel₂ t₁ 0)
    (ray₀ : ∀ y ∈ S₀.T.i.X.B.punct, ∃ r : ℝ, 0 < r ∧ S.d.ray (e₀ y) = r • tm S₀.T.i.X.Srf S.T.i.X.Srf e₀ y (S₀.d.ray y)) (ray₁ : ∀ y ∈ S₁.T.i.X.B.punct, ∃ r : ℝ, 0 < r ∧ S.d.ray (e₁ y) = r • tm S₁.T.i.X.Srf S.T.i.X.Srf e₁ y (S₁.d.ray y))
    (pt : ∀ i, ((h.parts h0 S.T.i.X.hB).surf i).S) (pt₁ : ∀ i, ((hσ.parts h01 S₁.T.i.X.hB).surf i).S) (hint : ∀ y, y ∈ range σ ↔ e₁ y ∈ range e₀)
    {ε : ((h.parts h0 S.T.i.X.hB).surf false).Iso ((hσ.parts h01 S₁.T.i.X.hB).surf false)} (hε : ∀ z, e₁ ((hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ z)) = (h.parts h0 S.T.i.X.hB).val false z) (hcε : CompatOn ε ((h.parts h0 S.T.i.X.hB).sys false) ((hσ.parts h01 S₁.T.i.X.hB).sys false))
    (hl₂ : S₂.l = []) {l₁ : List (endSystem δ S.T.i.X.hB).Γ} (hl₁ : l₁.map (fun x => x.1) = S₀.l.map (fun x => e₀ x.1) ++ S₁.l.map fun x => e₁ x.1) :
    Orientation.FourBlocksRestr (ptOpr hF.2 p hT) (readOr hF.2 hys (S.or hd hF hsec) hT) (ptOpr hF.2 p₀ hT₀) (readOr hF.2 hy₀ (S₀.or hd hF hsec) hT₀) (ptOpr hF.2 p₁ hT₁) (readOr hF.2 hy₁ (S₁.or hd hF hsec) hT₁) (ptOpr hF.2 p₂ hT₂) (readOr hF.2 hy₂ (S₂.or hd hF hsec) hT₂) Rel₀ Rel₁ Rel₂ (Weyl.koszulExp (ptPr S.𝒪 𝔉) S.l l₁).val := by
  -- there are no punctures on the common part
  have hno : ∀ x : ((hσ.parts h01 S₁.T.i.X.hB).sys true).Γ, False := fun x => by
    have h1 := S₂.all ⟨τ₂.φ x.1, (hcτ₂.Γ x.1).1 x.2⟩
    rw [hl₂] at h1
    exact List.not_mem_nil h1
  -- the orders
  refine Exists.elim (exists_list_iso (h.parts h0 S.T.i.X.hB) hcτ S₀.nodup S₀.all) fun lA hlA => ?_
  refine Exists.elim (exists_list_part (hσ.parts h01 S₁.T.i.X.hB) (l := S₁.l) false fun x _ => Exists.elim (Partition.IsSplit.exists_pt (𝒰 := hσ.parts h01 S₁.T.i.X.hB) x) fun i hi => by cases i; exacts [hi, Exists.elim hi fun z _ => (hno z).elim]) fun lC hlC => ?_
  have hCn : lC.Nodup := List.Nodup.of_map _ (hlC ▸ S₁.nodup)
  have hCa : ∀ x, x ∈ lC := fun x => (List.mem_map_of_injective (Partition.IsSplit.pt_injective false)).1 (hlC ▸ S₁.all _)
  refine Exists.elim (exists_list_iso (h.parts h0 S.T.i.X.hB) hcε hCn hCa) fun lB hlB => ?_
  have es : lA.map (Partition.IsSplit.pt (h.parts h0 S.T.i.X.hB) true) ++ lB.map (Partition.IsSplit.pt (h.parts h0 S.T.i.X.hB) false) = l₁ := by
    refine map_parts (h.parts h0 S.T.i.X.hB) ?_ ?_ hl₁
    · refine (List.map_congr_left fun x _ => (hτ x.1).symm).trans (Eq.trans ?_ ((congrArg (List.map e₀) hlA.2.2).symm.trans List.map_map))
      exact (List.map_map (l := lA) (f := fun x => τ.φ x.1) (g := e₀)).symm
    · refine (List.map_congr_left fun x _ => (hε x.1).symm).trans (Eq.trans ?_ ((congrArg (List.map fun x => e₁ x.1) hlC)))
      refine Eq.trans ?_ (((congrArg (List.map fun y => e₁ ((hσ.parts h01 S₁.T.i.X.hB).val false y)) hlB.2.2).symm.trans List.map_map).trans (List.map_map (l := lC) (f := Partition.IsSplit.pt (hσ.parts h01 S₁.T.i.X.hB) false) (g := fun x : (endSystem δ S₁.T.i.X.hB).Γ => e₁ x.1)).symm)
      exact (List.map_map (l := lB) (f := fun x => ε.φ x.1) (g := fun y => e₁ ((hσ.parts h01 S₁.T.i.X.hB).val false y))).symm
  -- the two block forms
  have B₀ := S.exists_blockForm_agree (S' := S₀) 𝒜 h hτ hcy hcy₀ hd hF hsec hT hT₀ hcτ pt (fun pt => CentreSetup.partRel_of_agree S S₀ 𝒜 hτ pt tot₀ r₀) ray₀ hlA.1 hlA.2.1 hlA.2.2 hlB.1 hlB.2.1 (perm_parts (h.parts h0 S.T.i.X.hB) hlA.1 hlA.2.1 hlB.1 hlB.2.1 S.nodup S.all)
  have B₁ := S₁.exists_blockForm_agree (S' := S₂) 𝒜 hσ hτ₂ hcy₁ hcy₂ hd hF hsec hT₁ hT₂ hcτ₂ pt₁ (fun pt => CentreSetup.partRel_of_agree S₁ S₂ 𝒜 hτ₂ pt tot₂ r₂) (fun y hy => (List.not_mem_nil (hl₂ ▸ S₂.all ⟨y, hy⟩)).elim) (lA := []) List.nodup_nil (fun x => (hno x).elim) (by rw [hl₂]; rfl) hCn hCa (by rw [hlC]; exact List.Perm.refl _)
  refine Exists.elim B₀ fun U B₀ => Exists.elim B₀ fun hW B₀ => Exists.elim B₀ fun A B₀ => Exists.elim B₀ fun Γ B₀ => Exists.elim B₀ fun a₀ B₀ => Exists.elim B₀ fun g₀ B₀ => ?_
  refine Exists.elim B₁ fun U₁ B₁ => Exists.elim B₁ fun hW₁ B₁ => Exists.elim B₁ fun A₁ B₁ => Exists.elim B₁ fun Γ₁ B₁ => Exists.elim B₁ fun a₁ B₁ => Exists.elim B₁ fun g₁ B₁ => ?_
  -- the second factors
  have hD : ∀ z v, tm S₁.T.i.X.Srf S.T.i.X.Srf e₁ ((hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ z)) (ε.D z v) = v := h₁.emb.tm_restIso (h.parts h0 S.T.i.X.hB) (hσ.parts h01 S₁.T.i.X.hB) hε
  have hrayε : ∀ y ∈ ((h.parts h0 S.T.i.X.hB).sys false).Γ, ∃ s : ℝ, 0 < s ∧ S₁.d.ray ((hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ y)) = s • ε.D y (S.d.ray ((h.parts h0 S.T.i.X.hB).val false y)) := fun y hy =>
    Exists.elim (ray₁ ((hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ y)) ((hcε.Γ y).1 hy)) fun r hr => ⟨r⁻¹, inv_pos.2 hr.1, h₁.emb.tm_injective ((hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ y)) (by
      rw [map_smul, hD y, ← hε y, hr.2, inv_smul_smul₀ hr.1.ne'])⟩
  have l0 : IsLocallyConstant fun _ : ((h.parts h0 S.T.i.X.hB).surf false).S => (0 : ℝ) := IsLocallyConstant.const (0 : ℝ)
  have ha : ∀ y ∉ ((h.parts h0 S.T.i.X.hB).sys false).pts, S.T.i.X.B.a ((h.parts h0 S.T.i.X.hB).val false y) = S₁.T.i.X.B.a ((hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ y)) + 0 := fun y _ => ((congrArg S.T.i.X.B.a (hε y)).symm.trans (h₁.a _).symm).trans (add_zero _).symm
  have hu : ∀ y ∉ ((h.parts h0 S.T.i.X.hB).sys false).pts, S.T.i.X.B.u ((h.parts h0 S.T.i.X.hB).val false y) = S₁.T.i.X.B.u ((hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ y)) := fun y _ => (congrArg S.T.i.X.B.u (hε y)).symm.trans (h₁.u _).symm
  have hZZ : ∀ y, (NodedSurface.Iso.refl S₁.T.i.X.Srf).φ ((hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ y)) ∈ S₁.T.i.X.B.special ↔ (NodedSurface.Iso.refl S.T.i.X.Srf).φ ((h.parts h0 S.T.i.X.hB).val false y) ∈ S.T.i.X.B.special := fun y =>
    (h₁.special S.T.i.X.hB.floor_node ((hσ.parts h01 S₁.T.i.X.hB).val false (ε.φ y))).symm.trans (iff_of_eq (congrArg (· ∈ S.T.i.X.B.special) (hε y)))
  have hϑ := angle_of_marked (c := fun _ => (0 : ℝ)) hcε 𝒜 l0 ha hu ((h.parts h0 S.T.i.X.hB).restr_map S.h false) ((hσ.parts h01 S₁.T.i.X.hB).restr_map S₁.h false) (S.marked.part (h.parts h0 S.T.i.X.hB) false) (S₁.marked.part (hσ.parts h01 S₁.T.i.X.hB) false) hrayε
  have el := order_eq (c := fun _ => (0 : ℝ)) hcε 𝒜 l0 ha hu ((h.parts h0 S.T.i.X.hB).restr_map S.h false) ((hσ.parts h01 S₁.T.i.X.hB).restr_map S₁.h false) hlB.2.2
  have hc₂ : ∀ t t₁, Rel₀ t 0 → Rel₁ t t₁ → CentreSetup.IsLooseRestr (𝒜 := 𝒜) S (NodedSurface.Iso.refl S.T.i.X.Srf) S.h (h.parts h0 S.T.i.X.hB) S₁ (NodedSurface.Iso.refl S₁.T.i.X.Srf) S₁.h (hσ.parts h01 S₁.T.i.X.hB) ε U.p U₁.p T T₁ t t₁ := fun t t₁ hr₀ hr₁ =>
    CentreSetup.isLooseRestr_of_pairs (r₀ t 0 hr₀) hτ hcτ (r₁ t t₁ hr₁) hτ₁ hcτ₁ hint hε hcε (B₀.2.2.1 t) (B₁.2.2.1 t₁) U.p U₁.p
  have es' : (Weyl.koszulExp (ptPr S₁.𝒪 𝔉) S₁.l (([] : List ((hσ.parts h01 S₁.T.i.X.hB).sys true).Γ).map (Partition.IsSplit.pt (hσ.parts h01 S₁.T.i.X.hB) true) ++ lC.map (Partition.IsSplit.pt (hσ.parts h01 S₁.T.i.X.hB) false))).val = 0 :=
    (congrArg (fun l => (Weyl.koszulExp (ptPr S₁.𝒪 𝔉) S₁.l l).val) hlC).trans ((congrArg ZMod.val (Weyl.koszulExp_self (ptPr S₁.𝒪 𝔉) S₁.nodup)).trans ZMod.val_zero)
  have es₀ : (Weyl.koszulExp (ptPr S.𝒪 𝔉) S.l (lA.map (Partition.IsSplit.pt (h.parts h0 S.T.i.X.hB) true) ++ lB.map (Partition.IsSplit.pt (h.parts h0 S.T.i.X.hB) false))).val = (Weyl.koszulExp (ptPr S.𝒪 𝔉) S.l l₁).val := congrArg (fun l => (Weyl.koszulExp (ptPr S.𝒪 𝔉) S.l l).val) es
  kernel_fill fourBlocksRestr_of_blockForms with (B₀ := B₀) (B₁ := B₁) (hc := hcε) (hl := l0) (ha := ha) (hu := hu) (hZZ := hZZ) (el := el) (hϑ := hϑ) (tot₀ := tot₀) (hcor := hcor) (hlo := hc₂) (es := es₀) (es' := es')

set_option maxHeartbeats 4000000 in
-- the types of the choices are large
/-- **The four operators at a union with a common part without punctures.** The parts `C₀`, `C₁` cover the building `B`, and `C₂` is their common part. `Rel₀`, `Rel₁`, `Rel₂` are the restrictions of the tangent vectors and of their images under the operators; a tangent vector of `B` which vanishes at `C₀` has a restriction to `C₁` which vanishes at `C₂`. -/
theorem CentreSetup.fourBlocksRestr
    (hcy : ∀ z, ¬ S.T.i.X.B.IsTrivialCyl z) (hcy₀ : ∀ z, ¬ S₀.T.i.X.B.IsTrivialCyl z) (hcy₁ : ∀ z, ¬ S₁.T.i.X.B.IsTrivialCyl z) (hcy₂ : ∀ z, ¬ S₂.T.i.X.B.IsTrivialCyl z) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F) {T₀ : ↥p₀.T →L[ℝ] ↥p₀.K} (hT₀ : T₀ ∈ p₀.linSet R.F) {T₁ : ↥p₁.T →L[ℝ] ↥p₁.K} (hT₁ : T₁ ∈ p₁.linSet R.F) {T₂ : ↥p₂.T →L[ℝ] ↥p₂.K} (hT₂ : T₂ ∈ p₂.linSet R.F)
    (hτ : ∀ z, e₀ (τ.φ z) = (h.parts h0 S.T.i.X.hB).val true z) (hcτ : CompatOn τ ((h.parts h0 S.T.i.X.hB).sys true) (endSystem δ S₀.T.i.X.hB)) (hτ₁ : ∀ z, e₁ (τ₁.φ z) = (h₁.parts h0 S.T.i.X.hB).val true z) (hcτ₁ : CompatOn τ₁ ((h₁.parts h0 S.T.i.X.hB).sys true) (endSystem δ S₁.T.i.X.hB))
    (hτ₂ : ∀ z, σ (τ₂.φ z) = (hσ.parts h01 S₁.T.i.X.hB).val true z) (hcτ₂ : CompatOn τ₂ ((hσ.parts h01 S₁.T.i.X.hB).sys true) (endSystem δ S₂.T.i.X.hB))
    {Rel₀ : ↥p.T → ↥p₀.T → Prop} {Rel₁ : ↥p.T → ↥p₁.T → Prop} {Rel₂ : ↥p₁.T → ↥p₂.T → Prop} (tot₀ : ∀ t, ∃ t', Rel₀ t t') (tot₂ : ∀ t, ∃ t', Rel₂ t t')
    (r₀ : ∀ t t', Rel₀ t t' → CentreSetup.IsRestrPair S S₀ e₀ h h0 τ t t' (T t) (T₀ t')) (r₁ : ∀ t t', Rel₁ t t' → CentreSetup.IsRestrPair S S₁ e₁ h₁ h0 τ₁ t t' (T t) (T₁ t')) (r₂ : ∀ t t', Rel₂ t t' → CentreSetup.IsRestrPair S₁ S₂ σ hσ h01 τ₂ t t' (T₁ t) (T₂ t'))
    (hcor : ∀ t, Rel₀ t 0 → ∃ t₁, Rel₁ t t₁ ∧ Rel₂ t₁ 0)
    (ray₀ : ∀ y ∈ S₀.T.i.X.B.punct, ∃ r : ℝ, 0 < r ∧ S.d.ray (e₀ y) = r • tm S₀.T.i.X.Srf S.T.i.X.Srf e₀ y (S₀.d.ray y)) (ray₁ : ∀ y ∈ S₁.T.i.X.B.punct, ∃ r : ℝ, 0 < r ∧ S.d.ray (e₁ y) = r • tm S₁.T.i.X.Srf S.T.i.X.Srf e₁ y (S₁.d.ray y))
    (hcov : ∀ x, x ∈ range e₀ ∨ x ∈ range e₁) (hint : ∀ y, y ∈ range σ ↔ e₁ y ∈ range e₀)
    (hl₂ : S₂.l = []) (hord : S₁.l = [] → S₀.l.map (fun x => e₀ x.1) = S.l.map fun x => x.1) {l₁ : List (endSystem δ S.T.i.X.hB).Γ} (hl₁ : l₁.map (fun x => x.1) = S₀.l.map (fun x => e₀ x.1) ++ S₁.l.map fun x => e₁ x.1) :
    Orientation.FourBlocksRestr (ptOpr hF.2 p hT) (readOr hF.2 hys (S.or hd hF hsec) hT) (ptOpr hF.2 p₀ hT₀) (readOr hF.2 hy₀ (S₀.or hd hF hsec) hT₀) (ptOpr hF.2 p₁ hT₁) (readOr hF.2 hy₁ (S₁.or hd hF hsec) hT₁) (ptOpr hF.2 p₂ hT₂) (readOr hF.2 hy₂ (S₂.or hd hF hsec) hT₂) Rel₀ Rel₁ Rel₂ (Weyl.koszulExp (ptPr S.𝒪 𝔉) S.l l₁).val := by
  have pr₁ : ∀ x : S₁.T.i.X.Srf.S, x ∈ S₁.T.i.X.B.punct → x ∈ range σ → False := fun x hx hr => Exists.elim hr fun y hy => List.not_mem_nil (hl₂ ▸ S₂.all ⟨y, (hσ.punct y).1 (hy ▸ hx)⟩)
  by_cases hs : Surjective e₀
  · have hs₂ : Surjective σ := fun y => (hint y).2 (hs _)
    have hl : S₁.l = [] := List.eq_nil_iff_forall_not_mem.2 fun y _ => pr₁ y.1 y.2 (hs₂ _)
    have B₀ := CentreSetup.exists_isSplit_onto (S := S) (S' := S₀) hs hτ hcy hcy₀ hd hF hsec hT hT₀ tot₀ r₀ ray₀ (hord hl)
    have B₁ := CentreSetup.exists_isSplit_onto (S := S₁) (S' := S₂) hs₂ hτ₂ hcy₁ hcy₂ hd hF hsec hT₁ hT₂ tot₂ r₂ (fun y hy => (List.not_mem_nil (hl₂ ▸ S₂.all ⟨y, hy⟩)).elim) (by rw [hl₂, hl]; rfl)
    have e : l₁ = S.l := List.map_injective_iff.2 Subtype.val_injective (hl₁.trans (by rw [hl, List.map_nil, List.append_nil]; exact hord hl))
    have e0 : (Weyl.koszulExp (ptPr S.𝒪 𝔉) S.l l₁).val = 0 := by rw [e]; exact (congrArg ZMod.val (Weyl.koszulExp_self (ptPr S.𝒪 𝔉) S.nodup)).trans ZMod.val_zero
    refine Exists.elim B₀ fun A B₀ => Exists.elim B₀ fun Γ B₀ => Exists.elim B₁ fun A₁ B₁ => Exists.elim B₁ fun Γ₁ B₁ => ?_
    intro C K
    exact K _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Γ _ _ _ A₁ Γ₁ _ _ _ (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) (near_of_eq fun _ => rfl) B₀.1 B₁.1 e0.symm rfl B₀.2 B₁.2 (glue_refl _ _) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl
  · let f₀ : ∀ i, Fintype ((h.parts h0 S.T.i.X.hB).sys i).Γ := fun i => (EndSystem.finite _).fintype
    let f₁ : ∀ i, Fintype ((h₁.parts h0 S.T.i.X.hB).sys i).Γ := fun i => (EndSystem.finite _).fintype
    let f₂ : ∀ i, Fintype ((hσ.parts h01 S₁.T.i.X.hB).sys i).Γ := fun i => (EndSystem.finite _).fintype
    refine Exists.elim (h.exists_restIso h₁ hσ h0 h01 S.T.i.X.hB S₁.T.i.X.hB hcov hint) fun ε hε => ?_
    refine Exists.elim (not_forall.1 hs) fun x hx => ?_
    refine Exists.elim (exists_pval (hU := (h.parts h0 S.T.i.X.hB).closed false) (y := x) hx) fun z _ => ?_
    refine S.T.i.X.nonempty_srf.elim fun _ => S₀.T.i.X.nonempty_srf.elim fun y₀ => S₂.T.i.X.nonempty_srf.elim fun y₂ => ?_
    exact CentreSetup.fourBlocksRestr_aux S S₀ S₁ S₂ S.𝒜 hcy hcy₀ hcy₁ hcy₂ hd hF hsec hT hT₀ hT₁ hT₂ hτ hcτ hτ₁ hcτ₁ hτ₂ hcτ₂ tot₀ tot₂ r₀ r₁ r₂ hcor ray₀ ray₁ (fun i => match i with | true => τ.φ.symm y₀ | false => z) (fun i => match i with | true => τ₂.φ.symm y₂ | false => ε.φ z) hint hε.1 hε.2 hl₂ hl₁

end Four

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["FourBlocksRestr", "exists_glue_second_restr", "fourBlocksRestr_of_blockForms", "fourBlocksRestr_aux", "fourBlocksRestr"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
