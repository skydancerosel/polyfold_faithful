import SFT.Perturbation.CollarExistsRatio
import SFT.Perturbation.DecompositionValue

/-!
# A decomposition, followed by the straightened members

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4.

Let `D'` be an exact decomposition of `α` at the depth `L'` into buildings `β'_b ≅ Ψ'_b(q'_b)`, with the coordinates of the charts `X'_b`. Let `F_b : Ψ'_b(q'_b) ≅ Ψ_b(q_b)` be isomorphisms to members of charts `X_b`, and let `Ψ_b(q''_b)` be the member `Ψ_b(q_b)`, straightened at the depth `L`.

* **`exists_nested`**: if the coordinates differ by constants `κ`, `1 ≤ |κ| ≤ e^{2π(L' - L)}`, then `α` has an exact decomposition at the depth `L` into the `Ψ_b(q''_b)`, with the coordinates of the charts `X_b`; its map is the composition, the depth of a point is that in the straightened member, and it has the same values of the collar formula.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Decomposition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- What holds for the points `[y]`, `y` near `z`, holds near `[z]`. -/
theorem eventually_of_pr {X : ChartData δ} {q : X.Sp 0} {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) {P : (surf X q).S → Prop} (h : ∀ᶠ y in 𝓝 z, P (X.pr q y)) : ∀ᶠ x in 𝓝 (X.pr q z), P x := by
  have hχ := bigDisc_hol (p := q) hz
  filter_upwards [(tendsto_chart hχ).eventually ((tendsto_chart_symm (X.𝓕.𝔅.free_hol z hz)).eventually h), eventually_left_inv hχ] with x a b
  rwa [← bigDisc_symm hz, b] at a

/-- The points `[z]` of the free punctures `z` are different. -/
theorem pr_free_injective {X : ChartData δ} {q : X.Sp 0} {z z' : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) (hz' : z' ∈ X.B.neg ∪ X.B.pos) (h : X.pr q z = X.pr q z') : z = z' :=
  MultiDisks.injOn_core (X.𝓕.agrees_parO q) (free_mem_core hz q) (free_mem_core hz' q) h

/-- The depth of a point does not depend on the names of the pieces. -/
theorem mem_reindex_shallow {K K' : Type} [Finite K] (ε : K' ≃ K) {ρ : EndStraightening H} {L M : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L d β α) (k : K') (y : (β (ε k)).dom.S) :
    (⟨k, y⟩ : Σ k, (β (ε k)).dom.S) ∈ (D.reindex ε).shallow M ↔ (⟨ε k, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := by
  constructor
  · intro h e he hp
    obtain ⟨e, rfl⟩ := (reindexPt ε β).surjective e
    have h1 := (mem_reindex_D ε D.φ e ⟨k, y⟩).2 hp
    exact (h e he h1).trans_eq (congrArg norm (reindex_h ε D.φ h1))
  · intro h e he hp
    exact (h (reindexPt ε β e) he ((mem_reindex_D ε D.φ e ⟨k, y⟩).1 hp)).trans_eq (congrArg norm (reindex_h ε D.φ hp)).symm

variable [CompactSpace Q] [HasProperEmbedding E Q] {K : Type} [Fintype K] {L L' σ σ' : ℝ} {d : K → DiscFam δ} {α : Building H 3 (δ.δ 0).δ} {X X' : K → ChartData δ}

/-- **A decomposition, followed by the straightened members.** -/
theorem exists_nested (hL : 0 < L) (hLL : L + 2 ≤ L') {β' : K → Building H 3 (δ.δ 0).δ} (D' : Decomposition stdRho L' d β' α) {q' : ∀ b, (X' b).Sp 0} {hq' : ∀ b, q' b ∈ (X' b).O} (Ψ' : ∀ b, Building.Iso (β' b) ((X' b).glued (q' b) (hq' b)))
    (hD' : D'.IsExact fun b => pullDiscs (Ψ' b) (normDiscs (X' b) (d b) σ' (q' b) (hq' b))) {q q'' : ∀ b, (X b).Sp 0} {hq : ∀ b, q b ∈ (X b).O} {hq'' : ∀ b, q'' b ∈ (X b).O} (F : ∀ b, Building.Iso ((X' b).glued (q' b) (hq' b)) ((X b).glued (q b) (hq b)))
    (hp : ∀ b, ((X b).glued (q b) (hq b)).IsPlain) (S : ∀ b, Decomposition stdRho L (fun _ : Unit => d b) (fun _ => (X b).glued (q'' b) (hq'' b)) ((X b).glued (q b) (hq b))) (hS : ∀ b, (S b).IsExact fun _ => normDiscs (X b) (d b) σ (q'' b) (hq'' b))
    (hΘ : ∀ b, ∀ y ∈ MultiDisks.dom (X b).𝓕.𝔅.𝒟 (gluePar (q'' b).1), (S b).Θ ⟨(), (X b).pr (q'' b) y⟩ = (X b).pr (q b) y)
    (hκ : ∀ b, ∀ z (_ : z ∈ (X b).B.neg ∪ (X b).B.pos) (x : ((X' b).glued (q' b) (hq' b)).dom.S), (F b).φ.φ x = (X b).pr (q b) z → ∀ h' ∈ normDiscs (X' b) (d b) σ' (q' b) (hq' b) x, ∀ h ∈ normDiscs (X b) (d b) σ (q'' b) (hq'' b) ((X b).pr (q'' b) z),
      ∃ κ : ℂ, 1 ≤ ‖κ‖ ∧ ‖κ‖ ≤ Real.exp (2 * Real.pi * (L' - L)) ∧ ∀ᶠ y in 𝓝 z, h'.1 ((F b).φ.symm.φ ((X b).pr (q b) y)) = κ * h.1 ((X b).pr (q'' b) y)) :
    ∃ D : Decomposition stdRho L d (fun b => (X b).glued (q'' b) (hq'' b)) α, D.IsExact (fun b => normDiscs (X b) (d b) σ (q'' b) (hq'' b)) ∧
      (∀ b, ∀ y ∈ MultiDisks.dom (X b).𝓕.𝔅.𝒟 (gluePar (q'' b).1), (⟨(), (X b).pr (q'' b) y⟩ : Σ _ : Unit, ((X b).glued (q'' b) (hq'' b)).dom.S) ∈ (S b).shallow (L + 4) → D.Θ ⟨b, (X b).pr (q'' b) y⟩ = D'.Θ ⟨b, (Ψ' b).φ.symm.φ ((F b).φ.symm.φ ((X b).pr (q b) y))⟩) ∧
      (∀ (M : ℝ) b (x : ((X b).glued (q'' b) (hq'' b)).dom.S), (⟨b, x⟩ : Σ b, ((X b).glued (q'' b) (hq'' b)).dom.S) ∈ D.shallow M ↔ (⟨(), x⟩ : Σ _ : Unit, ((X b).glued (q'' b) (hq'' b)).dom.S) ∈ (S b).shallow M) ∧
      ∀ (Λ : K → FormSpace δ → ℚ≥0) (e : α.Forms) (v : ℚ≥0), (∀ b (eb : ((X b).glued (q b) (hq b)).Forms), (S b).IsCollarValue (fun _ => Λ b) eb (Λ b (formClass _ eb))) → D'.IsCollarValue Λ e v → D.IsCollarValue Λ e v := by
  classical
  -- the inner decompositions, for the buildings `β'_b`
  let g : ∀ b, Building.Iso ((X b).glued (q b) (hq b)) (β' b) := fun b => ((Ψ' b).trans (F b)).symm
  let inn : ∀ b, Decomposition stdRho L (fun _ : Unit => d b) (fun _ => (X b).glued (q'' b) (hq'' b)) (β' b) := fun b => (S b).mapIso (hS b) hL isStraightening_stdRho (hp b) (g b)
  have hinn : ∀ b, (inn b).IsExact fun _ => normDiscs (X b) (d b) σ (q'' b) (hq'' b) := fun b => mapIso_isExact (hS b) hL isStraightening_stdRho (hp b) (g b)
  have hplain : ∀ b, (β' b).IsPlain := fun b => (hp b).iso (g b)
  have hg : ∀ b x, (F b).φ.φ ((Ψ' b).φ.φ ((g b).φ.φ x)) = x := fun b x => by
    exact ((Ψ' b).trans (F b)).φ.φ_symm_apply x
  have hΘz : ∀ b z, z ∈ (X b).B.neg ∪ (X b).B.pos → ∀ᶠ y in 𝓝 z, (inn b).Θ ⟨(), (X b).pr (q'' b) y⟩ = (g b).φ.φ ((X b).pr (q b) y) := fun b z hz => by
    filter_upwards [(MultiDisks.isOpen_core (𝒟 := (X b).𝓕.𝔅.𝒟) (a := gluePar (q'' b).1)).mem_nhds (free_mem_core hz (q'' b))] with y hy
    exact congrArg (g b).φ.φ (hΘ b y (MultiDisks.core_subset_dom hy))
  -- the constants
  have hex : ∀ e : Σ b, (β' b).dom.S, ∃ κ : ℂ, e ∈ freeEnds β' → 1 ≤ ‖κ‖ ∧ ‖κ‖ ≤ Real.exp (2 * Real.pi * (L' - L)) ∧ ∀ z (hz : z ∈ (X e.1).B.neg ∪ (X e.1).B.pos), (g e.1).φ.φ ((X e.1).pr (q e.1) z) = e.2 →
      ∀ᶠ y in 𝓝 z, D'.φ e ((g e.1).φ.φ ((X e.1).pr (q e.1) y)) = κ * (inn e.1).φ ⟨(), (X e.1).pr (q'' e.1) z⟩ ((X e.1).pr (q'' e.1) y) := by
    rintro ⟨b, x⟩
    by_cases he : (⟨b, x⟩ : Σ b, (β' b).dom.S) ∈ freeEnds β'
    · -- the puncture `z`
      have h1 : (g b).φ.symm.φ x ∈ ((X b).glued (q b) (hq b)).data.neg ∪ ((X b).glued (q b) (hq b)).data.pos := ((g b).symm.mem_free x).2 he
      rw [free_glued] at h1
      obtain ⟨z, hz, h2⟩ := h1
      have h3 : (g b).φ.φ ((X b).pr (q b) z) = x := by rw [h2]; exact (g b).φ.φ_symm_apply x
      obtain ⟨c1, h', c2, c3⟩ := hD'.coord ⟨b, x⟩ he
      have h4 : (⟨(), (X b).pr (q'' b) z⟩ : Σ _ : Unit, ((X b).glued (q'' b) (hq'' b)).dom.S) ∈ freeEnds (fun _ : Unit => (X b).glued (q'' b) (hq'' b)) := by
        change _ ∈ ((X b).glued (q'' b) (hq'' b)).data.neg ∪ ((X b).glued (q'' b) (hq'' b)).data.pos
        rw [free_glued]; exact mem_image_of_mem _ hz
      obtain ⟨c4, c5⟩ := (hinn b).coord _ h4
      have h5 : (F b).φ.φ ((Ψ' b).φ.φ x) = (X b).pr (q b) z := by rw [← h3]; exact hg b _
      obtain ⟨κ, k1, k2, k3⟩ := hκ b z hz _ h5 h' c2 _ c5
      refine ⟨κ, fun _ => ⟨k1, k2, fun z' hz' h6 => ?_⟩⟩
      obtain rfl : z' = z := pr_free_injective hz' hz ((g b).φ.φ.injective (h6.trans h3.symm))
      have t : Tendsto (fun y => (g b).φ.φ ((X b).pr (q b) y)) (𝓝 z') (𝓝 x) := by
        rw [← h3]; exact ((g b).φ.φ.continuous.tendsto _).comp (MultiDisks.continuousAt_proj _ (MultiDisks.core_subset_dom (free_mem_core hz' (q b))))
      filter_upwards [k3, t.eventually c3] with y a1 a2
      have a2 : D'.φ ⟨b, x⟩ ((g b).φ.φ ((X b).pr (q b) y)) = h'.1 ((Ψ' b).φ.φ ((g b).φ.φ ((X b).pr (q b) y))) := a2
      have a3 : (Ψ' b).φ.φ ((g b).φ.φ ((X b).pr (q b) y)) = (F b).φ.symm.φ ((X b).pr (q b) y) := (F b).φ.φ.injective ((hg b _).trans ((F b).φ.φ_symm_apply _).symm)
      rw [a2, a3, a1]; rfl
    · exact ⟨0, fun h => absurd h he⟩
  choose κ hκ' using hex
  -- a common radius
  obtain ⟨r, r1, r2, r3⟩ : ∃ r : ℝ, r < 1 ∧ D'.r ≤ r ∧ ∀ b, (inn b).r ≤ r := by
    have h1 : (range fun o : Option K => o.elim D'.r fun b => (inn b).r).Finite := finite_range _
    have h2 : (range fun o : Option K => o.elim D'.r fun b => (inn b).r).Nonempty := range_nonempty _
    obtain ⟨o, ho⟩ := h2.csSup_mem h1
    refine ⟨_, ?_, le_csSup h1.bddAbove ⟨none, rfl⟩, fun b => le_csSup h1.bddAbove ⟨some b, rfl⟩⟩
    rw [← ho]
    cases o with
    | none => exact D'.r_lt
    | some b => exact (inn b).r_lt
  let P : NestedPair (K := fun _ : K => Unit) stdRho L L' d (fun b _ => d b) (fun b _ => (X b).glued (q'' b) (hq'' b)) β' α :=
    { out := D'
      inn := inn
      Nout := _
      Ninn := fun b _ => normDiscs (X b) (d b) σ (q'' b) (hq'' b)
      out_exact := hD'
      inn_exact := hinn
      hρ := isStraightening_stdRho
      hL := hL
      hLL := hLL
      not_cyl := fun b => (hplain b).not_cyl
      not_iface := fun b => (hplain b).not_iface
      r := r
      r_lt := r1
      out_le := r2
      inn_le := r3
      κ := κ
      one_le := fun e he => (hκ' e he).1
      κ_le := fun e he => (hκ' e he).2.1
      germ := by
        rintro b ⟨⟨⟩, x⟩ he -
        have h1 : x ∈ ((X b).glued (q'' b) (hq'' b)).data.neg ∪ ((X b).glued (q'' b) (hq'' b)).data.pos := he
        rw [free_glued] at h1
        obtain ⟨z, hz, rfl⟩ := h1
        have h2 := (hΘz b z hz).self_of_nhds
        have h3 : (⟨b, (inn b).Θ ⟨(), (X b).pr (q'' b) z⟩⟩ : Σ b, (β' b).dom.S) ∈ freeEnds β' := by
          change (inn b).Θ _ ∈ (β' b).data.neg ∪ (β' b).data.pos
          rw [h2]
          refine ((g b).mem_free _).2 ?_
          rw [free_glued]; exact mem_image_of_mem _ hz
        refine eventually_of_pr hz ?_
        filter_upwards [hΘz b z hz, (hκ' _ h3).2.2 z hz h2.symm] with y a1 a2
        change D'.φ ⟨b, (inn b).Θ ⟨(), (X b).pr (q'' b) z⟩⟩ ((inn b).Θ ⟨(), (X b).pr (q'' b) y⟩) = _
        rw [a1]; exact a2 }
  let ε : K ≃ Σ _ : K, Unit := (Equiv.sigmaPUnit K).symm
  refine ⟨P.comp.reindex ε, reindex_isExact ε P.comp_isExact, fun b y hy hs => ?_, fun M b x => ?_, fun Λ e v hΛ hv => ?_⟩
  · refine (NestedPair.comp_Θ (P := P) (c := b) (b := ()) (x := (X b).pr (q'' b) y) hs).trans ?_
    exact congrArg (fun x => D'.Θ ⟨b, x⟩) (congrArg (g b).φ.φ (hΘ b y hy))
  · refine (mem_reindex_shallow ε P.comp b x).trans ?_
    exact NestedPair.mem_shallow_iff (P := P) (c := b) (p := ⟨(), x⟩)
  · refine (reindex_isCollarValue (β := fun i : Σ _ : K, Unit => (X i.1).glued (q'' i.1) (hq'' i.1)) ε (D := P.comp) (Λ := fun i => Λ i.1)).2 ?_
    refine NestedPair.isCollarValue_comp (P := P) (Λ' := Λ) (Λ := fun b _ => Λ b) (fun b eb => ?_) hv
    have h1 := mapIso_isCollarValue (hS b) hL isStraightening_stdRho (hp b) (g b) (hΛ b ((g b).symm.actCLE eb))
    have h2 : (g b).actCLE ((g b).symm.actCLE eb) = eb := by
      rw [← Building.Iso.actCLE_trans, show (g b).symm.trans (g b) = Building.Iso.refl _ from Building.Iso.ext (by ext x; exact (g b).φ.φ_symm_apply x), Building.Iso.actCLE_refl]
    rw [h2, formClass_iso] at h1
    exact h1

end SFT.Perturbation
