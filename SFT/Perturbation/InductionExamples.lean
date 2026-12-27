import SFT.Perturbation.InductionCollarAt
import SFT.Perturbation.CollarExistsInput

/-!
# Examples of good decompositions and of nested decompositions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.7.

The conditions of `InductionInnerRatio.lean`, `InductionGoodAt.lean`, `InductionCollarAt.lean` and `DecompositionCompose.lean` can be met: for a connected building with one floor and **no free punctures**, which is glued from itself alone.

* **`NestedPair.ofClosed`**: two nested decompositions.
* **`goodAt_of_closed`**: `GoodAt` at all points of a chart; so there are `DecAt`.
* **`pieceGood_of_closed`**: `PieceGood` near the centre, for any second chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]

/-- **Two nested decompositions**, of a building without free punctures. -/
def NestedPair.ofClosed (d : DiscFam δ) {α : Building H 3 (δ.δ 0).δ} (h0 : α.data.neg ∪ α.data.pos = ∅) (hα : α.IsPlain) {L L' : ℝ} (hL : 0 < L) (hLL : L + 2 ≤ L') :
    NestedPair (C := Unit) (K := fun _ => Unit) stdRho L L' (fun _ => d) (fun _ _ => d) (fun _ _ => α) (fun _ => α) α where
  out := Decomposition.single stdRho L' d α h0
  inn _ := Decomposition.single stdRho L d α h0
  Nout _ _ := univ
  Ninn _ _ _ := univ
  out_exact := Decomposition.single_isExact stdRho L' d α h0 _
  inn_exact _ := Decomposition.single_isExact stdRho L d α h0 _
  hρ := isStraightening_stdRho
  hL := hL
  hLL := hLL
  not_cyl _ := hα.not_cyl
  not_iface _ := hα.not_iface
  r := max (Decomposition.single stdRho L' d α h0).r (Decomposition.single stdRho L d α h0).r
  r_lt := max_lt (Decomposition.single stdRho L' d α h0).r_lt (Decomposition.single stdRho L d α h0).r_lt
  out_le := le_max_left _ _
  inn_le _ := le_max_right _ _
  κ _ := 1
  one_le e he := absurd (show e.2 ∈ α.data.neg ∪ α.data.pos from he) (by rw [h0]; exact notMem_empty _)
  κ_le e he := absurd (show e.2 ∈ α.data.neg ∪ α.data.pos from he) (by rw [h0]; exact notMem_empty _)
  germ _ e he := absurd (show e.2 ∈ α.data.neg ∪ α.data.pos from he) (by rw [h0]; exact notMem_empty _)

/-- The value of the collar formula for the decomposition of a building without free punctures into itself. -/
theorem Decomposition.single_isCollarValue (L : ℝ) (d : DiscFam δ) (α : Building H 3 (δ.δ 0).δ) (h0 : α.data.neg ∪ α.data.pos = ∅) (Λ : FormSpace δ → ℚ≥0) (e : α.Forms) :
    (Decomposition.single stdRho L d α h0).IsCollarValue (fun _ => Λ) e (Λ (formClass α e)) := by
  have h1 : ∀ e' : Σ _ : Unit, α.dom.S, e' ∉ freeEnds (fun _ : Unit => α) := fun e' he => by
    have h2 : e'.2 ∈ α.data.neg ∪ α.data.pos := he
    rw [h0] at h2; exact h2
  have h2 : (Decomposition.single stdRho L d α h0).IsCoreForm e fun _ => e := by
    refine ⟨fun b y _ v => ?_, fun b y hy => absurd (fun e' he => absurd he (h1 e')) hy, fun x hx => absurd rfl (hx () x fun e' he => absurd he (h1 e'))⟩
    change e.eval y v = e.eval y (tm α.dom α.dom (fun y => y) y v)
    exact congrArg (e.eval y) (congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_id (I := 𝓘(ℝ, E2)) (x := y))).symm
  refine ⟨fun eb h => ?_, fun h => absurd ⟨_, h2⟩ h⟩
  rw [h.unique _ h2]; exact (Fintype.prod_unique (fun _ : Unit => Λ (formClass α e))).symm

variable {y : Building H 3 (δ.δ 0).δ} {X : ChartData δ} (Φ : Building.Iso y (X.glued X.center X.center_mem)) (hc : y.cls.IsConn) (ht : y.data.top = 0)

/-- The identification of the only piece of `y` with the centre of `X`. -/
def closedIso (b : y.floorPieces) : Building.Iso (y.piece b) (X.glued X.center X.center_mem) := (Building.exists_pieceIso hc ht b).choose.trans Φ

/-- **All members are good**, for a building without free punctures, with the chart at `y` also as the chart at its piece. -/
theorem goodAt_of_closed (h0 : X.B.neg ∪ X.B.pos = ∅) (d : DiscFam δ) (Λ : FormSpace δ → ℚ≥0) (σ L : ℝ) {U : Set (X.Sp 0)} (𝒩 : PieceTest (Xb := fun _ => X) Φ (closedIso Φ hc ht)) (T : ∀ (x : X.Sp 0) (_ : y.floorPieces), (NodedSurface.sigma X.Y).S → (surf X x).S)
    {x : X.Sp 0} (hxU : x ∈ U) : GoodAt (Xb := fun _ => X) Φ (closedIso Φ hc ht) (fun _ => d) (fun _ => Λ) Λ d σ (fun _ => U) 𝒩 L ∅ T x := fun hx => by
  have h1 : (X.glued x hx).data.neg ∪ (X.glued x hx).data.pos = ∅ := by
    have h2 := CenterFam.free_glued (A := X.toFam) (mem_toFam hx).choose
    rw [show X.toFam.B.neg ∪ X.toFam.B.pos = ∅ from h0, image_empty] at h2; exact h2
  have h2 : ∀ e : chartEnds fun _ : y.floorPieces => X, False := fun e => by
    have h3 : e.1.2 ∈ X.B.neg ∪ X.B.pos := e.2
    rw [h0] at h3; exact h3
  have hsub := Building.subsingleton_floorPieces hc ht
  let ε : y.floorPieces ≃ Unit := ⟨fun _ => (), fun _ => Classical.arbitrary _, fun b => hsub _ b, fun _ => rfl⟩
  let D := (Decomposition.single stdRho L d (X.glued x hx) h1).reindex ε
  have h4 : ∀ e : Σ _ : y.floorPieces, (X.glued x hx).dom.S, e ∉ freeEnds (fun _ : y.floorPieces => X.glued x hx) := fun e he => by
    have h5 : e.2 ∈ (X.glued x hx).data.neg ∪ (X.glued x hx).data.pos := he
    rw [h1] at h5; exact h5
  refine ⟨⟨X.glued x hx, Building.Iso.refl _, fun _ => x, fun _ => hx, fun _ => X.glued x hx, fun _ => Building.Iso.refl _, D,
      Decomposition.reindex_isExact ε (N := fun _ => pullDiscs (Building.Iso.refl _) (normDiscs X d σ x hx)) (Decomposition.single_isExact stdRho L d _ h1 _),
      fun b z hz => (h2 ⟨⟨b, z⟩, hz⟩).elim, fun e => (h2 e).elim, fun e => (h2 e).elim⟩, fun _ => hxU, fun b i z hz => ⟨z, 𝒩.mem b i z hz z ?_, rfl⟩, fun b ζ hζ => absurd hζ (h4 ⟨b, ζ⟩),
    fun e => (Decomposition.reindex_isCollarValue ε (Λ := fun _ => Λ)).2 (Decomposition.single_isCollarValue L d _ h1 Λ e), fun b i z _ e he => absurd he (h4 e)⟩
  change X.pr X.center z = Φ.φ.φ (y.pieceIncl b ((closedIso Φ hc ht b).φ.symm.φ (X.pr X.center z)))
  rw [← (Building.exists_pieceIso hc ht b).choose_spec]
  exact ((closedIso Φ hc ht b).φ.φ_symm_apply _).symm

/-- **`PieceGood` holds near the centre** of every chart `Z` at `y`, for a building `y` without free punctures. -/
theorem pieceGood_of_closed (h0 : X.B.neg ∪ X.B.pos = ∅) {W : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : IsDiscField W d) (hW : y ∈ W) (Λ : FormSpace δ → ℚ≥0) (σ L : ℝ) {U : Set (X.Sp 0)} (hU : U ∈ 𝓝 X.center) (𝒩 : PieceTest (Xb := fun _ => X) Φ (closedIso Φ hc ht))
    (T : ∀ (x : X.Sp 0) (_ : y.floorPieces), (NodedSurface.sigma X.Y).S → (surf X x).S) {Z : ChartData δ} (Φ₀ : Building.Iso (Z.toFam.glued Z.toFam.center Z.toFam.center_mem) (X.glued X.center X.center_mem)) (C : FamChange Z.toFam X X.center_mem Φ₀) :
    ∃ a m : (chartEnds fun _ : y.floorPieces => X) → ℝ, (∀ e, 0 < a e) ∧ ∀ᶠ r in 𝓝 Z.center, PieceGood (Xb := fun _ => X) Φ (closedIso Φ hc ht) (fun _ => d) (fun _ => Λ) Λ d σ (fun _ => U) 𝒩 L ∅ T C a m r := by
  have g : Building.Iso y (Z.glued Z.center Z.center_mem) := Φ.trans (Building.Iso.symm (α := Z.glued Z.center Z.center_mem) Φ₀)
  refine exists_pieceGood C hd (hd.invariant _ _ ⟨g⟩ hW) (fun r hr => (ChartData.isPlain_of_iso (by rw [cls_eq_of_iso g]; exact hc) (g.top.trans ht) hr (Building.Iso.refl _)).1) ?_ fun e => ?_
  · filter_upwards [hU] with x hx using goodAt_of_closed Φ hc ht h0 d Λ σ L 𝒩 T hx
  · have h3 : e.1.2 ∈ X.B.neg ∪ X.B.pos := e.2
    rw [h0] at h3; exact h3.elim

end SFT
