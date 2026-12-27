import SFT.Perturbation.CollarExistsNest
import SFT.Perturbation.InductionNearGood
import SFT.Perturbation.PlainNear

/-!
# A building with one floor: the collar formula and the coherence

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4, D1.7, D1.8.

Let `y` be a connected building with one floor. It has one piece, `y` itself. If `Λ` satisfies (EB) near `y` and `d` is a field of discs near `y`, then `Λ` is given near `y` by the collar formula with the data `(d, Λ)` of the piece, and `d` is coherent with `d` near `y`. So the statements for buildings with one floor have the same form as those for the products of solutions. The input is the existence of the straightened members, `HasStraightMembers`.

* `Decomposition.reindex_carriesDiscs`, `NearDecompositionId.mono`.
* **`isCollarAt_oneFloor`**, **`isCoherentAt_oneFloor`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The coordinates are carried under other names of the pieces. -/
theorem Decomposition.reindex_carriesDiscs {K K' : Type} [Finite K] [Finite K'] (ε : K' ≃ K) {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {D : Decomposition ρ L d β α} {d' : DiscFam δ}
    (h : D.CarriesDiscs d') : (D.reindex ε).CarriesDiscs d' := fun k ζ hζ hA hΘ => h (ε k) ζ hζ hA hΘ

variable [CompactSpace Q]

theorem NearDecompositionId.mono {ρ : EndStraightening H} {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {G G' : ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}, Decomposition ρ L db β α → Prop}
    (h : NearDecompositionId ρ p db G) (hG : ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L db β α), G D → G' D) : NearDecompositionId ρ p db G' := by
  intro X Xb Φ Φb hX hXb
  filter_upwards [h X Xb Φ Φb hX hXb] with σ h1 U hU 𝒩
  filter_upwards [h1 U hU 𝒩] with L h2
  filter_upwards [h2] with x h3 hx
  obtain ⟨α, Ψ₀, q, hq, β, Ψ, a1, D, a2, a3, a4⟩ := h3 hx
  exact ⟨α, Ψ₀, q, hq, β, Ψ, a1, D, a2, a3, hG D a4⟩

variable [HasProperEmbedding E Q]

/-- **The building `y` is its only part**: the inclusion of every part is an isomorphism. This holds for a connected building with one floor and its connected pieces, and also for a block with one floor. -/
def Building.IsWhole (y : Building H 3 (δ.δ 0).δ) [y.Partition] : Prop := ∀ b : y.floorPieces, ∃ f : Building.Iso (y.piece b) y, ∀ z, f.φ.φ z = y.pieceIncl b z

theorem Building.IsWhole.subsingleton {y : Building H 3 (δ.δ 0).δ} [y.Partition] (h : y.IsWhole) (b b' : y.floorPieces) : b = b' := by
  have h1 : ∀ b : y.floorPieces, ∀ z, z ∈ Building.pieceSet b := fun b z => by
    obtain ⟨f, hf⟩ := h b
    obtain ⟨w, hw⟩ := f.φ.φ.surjective z
    exact (show range (y.pieceIncl b) = Building.pieceSet b from y.dom.range_incl _) ▸ ⟨w, (hf w).symm.trans hw⟩
  by_contra hne
  exact disjoint_left.1 (Building.Partition.disjoint hne) (h1 b (Building.pieceBase b)) (h1 b' (Building.pieceBase b))

/-- **The decompositions near a building with one floor**: into the straightened member. -/
theorem nearDecomposition_oneFloor {R : CRRep δ} {D : ClassData δ} {K : Type} [DataKeys δ K] {a : K} (h : EndBlind R D a) {y : Building H 3 (δ.δ 0).δ} [y.Partition] (hy₁ : y.IsPlain) (hy₂ : y.IsWhole) (hy : buildingClass δ y ∈ D.U) {V : Set (Building H 3 (δ.δ 0).δ)}
    (hd : IsDiscField V D.d) (hV : y ∈ V) (hM : ∀ X : ChartData δ, X.IsFull → HasStraightMembers X D.d) :
    NearDecompositionId stdRho y (fun _ => D.d) fun {_ _ α} D' => D'.CarriesDiscs D.d ∧ (∀ x, ¬ α.data.IsTrivialCyl x) ∧ ∀ e : α.Forms, D'.IsCollarValue (fun _ => D.Λ) e (D.Λ (formClass α e)) := by
  intro X Xb Φ Φb hX hXb
  have hsub := hy₂.subsingleton
  let b₀ : y.floorPieces := Classical.arbitrary _
  obtain ⟨f₀, hf₀⟩ := hy₂ b₀
  let Y := Xb b₀
  let g : Building.Iso y (Y.glued Y.center Y.center_mem) := f₀.symm.trans (Φb b₀)
  let Φ₀ : Building.Iso (X.toFam.glued X.toFam.center X.toFam.center_mem) (Y.glued Y.center Y.center_mem) := Φ.symm.trans g
  let C : FamChange X.toFam Y Y.center_mem Φ₀ := (FamChange.nonempty _ Φ₀).some
  have hVY : Y.glued Y.center Y.center_mem ∈ V := hd.invariant _ _ ⟨g⟩ hV
  have hpl : (Y.glued Y.center Y.center_mem).IsPlain := hy₁.iso g
  have hVY' := hVY
  -- the members which are straightened have the same coordinates
  have hf : (Y.B.neg ∪ Y.B.pos).Finite := Y.hB.finite_neg.union Y.hB.finite_pos
  have := hf.to_subtype
  choose ℓz Uz hUz hreads using fun z : ↥(Y.B.neg ∪ Y.B.pos) => exists_reads_same (hd.form Y hVY z.1 z.2)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ∀ z, ℓz z ≤ ℓ := let ⟨M, hM⟩ := (finite_range ℓz).bddAbove; ⟨M, fun z => hM (mem_range_self z)⟩
  have hW : (⋂ z, Uz z) ∈ 𝓝 Y.center := iInter_mem.2 hUz
  have hclsY : buildingClass δ (Y.glued Y.center Y.center_mem) ∈ D.U := by
    have h1 : buildingClass δ y = buildingClass δ (Y.glued Y.center Y.center_mem) := (buildingClass_eq_iff none).2 ⟨g⟩
    exact h1 ▸ hy
  filter_upwards [h.exists_oneFloor (hXb b₀) hclsY hpl hd hVY (hM Y (hXb b₀))] with σ h1 U hU 𝒩
  -- the test in the chart `X`
  let 𝒩₀ : NearTest (fun _ : Unit => NodedSurface.sigma Y.Y) (NodedSurface.sigma X.Y) (fun _ => Y.B.punct ∪ (NodedSurface.sigma Y.Y).nodalPts) (fun _ => pieceRel Φ Φb b₀) :=
    ⟨fun _ => 𝒩.m b₀, fun _ => 𝒩.C b₀, fun _ => 𝒩.V b₀, fun _ => 𝒩.compact b₀, fun _ => 𝒩.off b₀, fun _ => 𝒩.isOpen b₀, fun _ => 𝒩.mem b₀⟩
  have hrel : ∀ (_ : Unit) (y₀ : (NodedSurface.sigma X.Y).S) (z : (NodedSurface.sigma Y.Y).S) (s : (NodedSurface.sigma X.Y).S), Φ₀.φ.φ (X.toFam.pr X.toFam.center y₀) = Y.pr Y.center z → y₀ = s → pieceRel Φ Φb b₀ z s := by
    rintro - y₀ z _ e1 rfl
    have e2 : (Φb b₀).φ.symm.φ (Y.pr Y.center z) = f₀.φ.symm.φ (Φ.φ.symm.φ (X.pr X.center y₀)) := by
      rw [← e1]; exact (Φb b₀).φ.symm_φ_apply _
    change X.pr X.center y₀ = Φ.φ.φ (y.pieceIncl b₀ ((Φb b₀).φ.symm.φ (Y.pr Y.center z)))
    rw [e2, ← hf₀, f₀.φ.φ_symm_apply]; exact (Φ.φ.φ_symm_apply _).symm
  obtain ⟨𝒩', hN⟩ := FamChange.exists_pullTest (K := Unit) (A := fun _ => X.toFam) (Xb := fun _ => Y) (Φ := fun _ => Φ₀) (fun _ => C) (S := NodedSurface.sigma X.Y) (R := fun _ y₀ s => y₀ = s)
    (fun _ V hV => by
      have h1 : {y₀ : (NodedSurface.sigma X.Y).S | ∀ s, y₀ = s → s ∈ V} = V := by ext y₀; exact ⟨fun h => h y₀ rfl, by rintro h _ rfl; exact h⟩
      exact h1.symm ▸ hV) hrel 𝒩₀
  have hN := hN ()
  -- the points of the compact sets
  let C₀ : Set (NodedSurface.sigma Y.Y).S := ⋃ i, 𝒩.C b₀ i
  have hC₀ : Core Y C₀ := ⟨isCompact_iUnion fun i => 𝒩.compact b₀ i, fun z hz => let ⟨i, hi⟩ := mem_iUnion.1 hz; 𝒩.off b₀ i z hi⟩
  have hvis := visible_center hC₀
  filter_upwards [h1 ℓ (U b₀ ∩ ((⋂ z, Uz z) ∩ {q | q ∈ Y.O → ∀ x ∈ C₀, x ∈ MultiDisks.dom Y.𝓕.𝔅.𝒟 (gluePar q.1)})) (inter_mem (hU b₀) (inter_mem hW (hvis.mono fun q hq hO x hx => (hq hO x hx).1)))] with L h2
  filter_upwards [C.eventually_iso, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually h2), eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hW), hN, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually ((hXb b₀).eventually_isPlain hpl))] with x c1 c2 c3 c4 c5 hx
  obtain ⟨hx', -⟩ := mem_toFam hx
  obtain ⟨-, -, hr, Ψx, hΨx⟩ := c1 hx'
  obtain ⟨q', hq', ⟨u1, u2, u3⟩, ha, D', hD', hΘ, hval⟩ := c2 hx' hr
  have c3 := c3 hx'
  let Ψ₀ : Building.Iso (Y.glued (C.f x) hr) (X.glued x hx) := Ψx.symm
  let ε : y.floorPieces ≃ Unit := ⟨fun _ => (), fun _ => b₀, fun b => hsub b₀ b, fun _ => rfl⟩
  -- the data at the only piece
  obtain ⟨q, hq, Ψ, hqU, hNN, hpr⟩ : ∃ (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (Ψ : ∀ b, Building.Iso (Y.glued q' hq') ((Xb b).glued (q b) (hq b))), (∀ b, q b ∈ U b) ∧
      (∀ b, ∀ z : (Y.glued q' hq').dom.S, normDiscs Y D.d σ q' hq' z ⊆ pullDiscs (Ψ b) (normDiscs (Xb b) D.d σ (q b) (hq b)) z) ∧
      ∀ b i, ∀ z ∈ 𝒩.C b i, ∃ s ∈ 𝒩.V b i, Ψx.φ.symm.φ (D'.Θ ⟨(), (Ψ b).φ.symm.φ ((Xb b).pr (q b) z)⟩) = X.pr x s := by
    have key : ∀ b, b₀ = b → ∃ (q : (Xb b).Sp 0) (hq : q ∈ (Xb b).O) (Ψ : Building.Iso (Y.glued q' hq') ((Xb b).glued q hq)), q ∈ U b ∧
        (∀ z : (Y.glued q' hq').dom.S, normDiscs Y D.d σ q' hq' z ⊆ pullDiscs Ψ (normDiscs (Xb b) D.d σ q hq) z) ∧
        ∀ i, ∀ z ∈ 𝒩.C b i, ∃ s ∈ 𝒩.V b i, Ψx.φ.symm.φ (D'.Θ ⟨(), Ψ.φ.symm.φ ((Xb b).pr q z)⟩) = X.pr x s := by
      rintro _ rfl
      refine ⟨q', hq', Building.Iso.refl _, u1, fun z h hh => ⟨h, hh, Eventually.of_forall fun _ => rfl⟩, fun i z hz => ?_⟩
      obtain ⟨j, y₁, d1, d2, d3⟩ := c4 hx' hr Ψx hΨx i z hz
      refine ⟨y₁, d3 (𝒩'.mem () j y₁ d1 y₁ rfl), ?_⟩
      change Ψx.φ.symm.φ (D'.Θ ⟨(), Y.pr q' z⟩) = _
      rw [hΘ z (u3 hq' z (mem_iUnion.2 ⟨i, hz⟩))]; exact d2
    choose q hq Ψ k1 k2 k3 using fun b => key b (hsub b₀ b)
    exact ⟨q, hq, Ψ, k1, k2, k3⟩
  refine ⟨_, Ψ₀, q, hq, fun _ => Y.glued q' hq', Ψ, hqU, D'.reindex ε, (Decomposition.reindex_isExact ε hD').mono fun b z _ => hNN b z, fun b i z hz => hpr b i z hz, ?_, ?_, fun e => (Decomposition.reindex_isCollarValue ε (D := D') (Λ := fun _ => D.Λ)).2 (hval e)⟩
  · refine Decomposition.reindex_carriesDiscs ε ?_
    rintro ⟨⟩ ζ hζ - -
    rw [free_glued] at hζ
    obtain ⟨z, hz, rfl⟩ := hζ
    obtain ⟨k, ⟨h₁, k1, k2⟩, h₂, k3, k4⟩ := hreads ⟨z, hz⟩ (C.f x) (mem_iInter.1 c3 _) q' (mem_iInter.1 u2 _) hr hq' (ha.anti (hℓ _))
    have e0 : D'.Θ ⟨(), Y.pr q' z⟩ = Y.pr (C.f x) z := hΘ z (MultiDisks.core_subset_dom (free_mem_core hz q'))
    have key : ∀ x₀ : (surf Y (C.f x)).S, x₀ = Y.pr (C.f x) z → ∃ h' : CoordAt (surf Y (C.f x)) x₀, D.d (Y.glued (C.f x) hr) x₀ = Perturbation.DiscAt.mk h' ∧ h'.1 = h₁.1 := by
      rintro _ rfl; exact ⟨h₁, k1, rfl⟩
    obtain ⟨h', k5, k6⟩ := key _ e0
    refine ⟨h₂, h', k3, k5, eventually_of_pr hz ?_⟩
    filter_upwards [k2, k4, (MultiDisks.isOpen_core (𝒟 := Y.𝓕.𝔅.𝒟) (a := gluePar q'.1)).mem_nhds (free_mem_core hz q')] with w w1 w2 w3
    rw [hΘ w (MultiDisks.core_subset_dom w3), k6, w1, w2]
  · exact (c5 hx' hr (Building.Iso.refl _)).not_cyl

/-- **The collar formula near a connected building with one floor**, with the data of the class itself. -/
theorem isCollarAt_oneFloor {R : CRRep δ} {D : ClassData δ} {K : Type} [DataKeys δ K] {a : K} (h : EndBlind R D a) {y : Building H 3 (δ.δ 0).δ} [y.Partition] (hy₁ : y.IsPlain) (hy₂ : y.IsWhole) (hy : buildingClass δ y ∈ D.U) {V : Set (Building H 3 (δ.δ 0).δ)}
    (hd : IsDiscField V D.d) (hV : y ∈ V) (hM : ∀ X : ChartData δ, X.IsFull → HasStraightMembers X D.d) : IsCollarAt stdRho y (fun _ => D.d) (fun _ => D.Λ) D.Λ :=
  (nearDecomposition_oneFloor h hy₁ hy₂ hy hd hV hM).mono fun _ h => h.2.2

/-- **The field of discs is coherent with itself** near a connected building with one floor. -/
theorem isCoherentAt_oneFloor {R : CRRep δ} {D : ClassData δ} {K : Type} [DataKeys δ K] {a : K} (h : EndBlind R D a) {y : Building H 3 (δ.δ 0).δ} [y.Partition] (hy₁ : y.IsPlain) (hy₂ : y.IsWhole) (hy : buildingClass δ y ∈ D.U) {V : Set (Building H 3 (δ.δ 0).δ)}
    (hd : IsDiscField V D.d) (hV : y ∈ V) (hM : ∀ X : ChartData δ, X.IsFull → HasStraightMembers X D.d) : IsCoherentAt stdRho y (fun _ => D.d) D.d :=
  (nearDecomposition_oneFloor h hy₁ hy₂ hy hd hV hM).mono fun _ h => ⟨h.1, fun x _ hx => absurd hx (h.2.1 x)⟩

end SFT
