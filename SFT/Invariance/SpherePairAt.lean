import SFT.Invariance.SpherePartition
import SFT.Invariance.ReplChart
import SFT.Perturbation.CoherentDiscsUnique
import SFT.Invariance.SphereStepStatement
import SFT.Perturbation.InductionDiscEnds
import SFT.Perturbation.InductionNearGood

/-!
# Two decompositions of a building with a constant marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 15.

* `exists_replForm`, `exists_form_of_repl`: the forms of `α` and of `repl q α` correspond to each other off the marked sphere.
* `viaSphere_repl`, `discVia_repl`: the functor `Λ ∘ r_q` and the discs `d ∘ r_q` in terms of `repl q α`.
* **`PairAt`**: near `γ` there is a decomposition with the property `G`, whose replacement is equivalent to a decomposition of `repl q γ` with the property `G'`.
* **`PairAt.collar`**: if `G` is the collar formula for `Λ₁` and `G'` the collar formula for `Λ`, then `Λ₁ = Λ ∘ r_q` at `γ`.
* **`PairAt.discs`**: if `G` is the coherence of `d₁` and `G'` the coherence of `d'`, then `d₁ = d' ∘ r_q` at `γ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Forms -/

section Forms

variable {α : Building H 3 (δ.δ 0).δ} {q : Q}

/-- A form off an open and closed set, for two buildings on the same surface whose data agree off this set. -/
theorem exists_form_off {S : NodedSurface} {B B' : BuildingData H S} {h : B.IsBuilding 3 (δ.δ 0).δ} {h' : B'.IsBuilding 3 (δ.δ 0).δ} {C : Set S.S} (hC : IsClopen C) (hp : B'.punct = B.punct) (ho : B'.orbit = B.orbit) (hu : ∀ y ∉ C, B'.u y = B.u y)
    (e : (⟨S, B, h⟩ : Building H 3 (δ.δ 0).δ).Forms) : ∃ e' : (⟨S, B', h'⟩ : Building H 3 (δ.δ 0).δ).Forms, ∀ y : S.S, (y ∈ C → e'.down.1 y = 0) ∧ (y ∉ C → e'.down.1 y = e.down.1 y) := by
  let α : Building H 3 (δ.δ 0).δ := ⟨S, B, h⟩
  let α' : Building H 3 (δ.δ 0).δ := ⟨S, B', h'⟩
  have hpt : ∀ y : S.S, y ∈ (α'.ends δ).pts ↔ y ∈ (α.ends δ).pts := fun y => (mem_pts_ends (α := α') (x := y)).trans (Iff.trans (by change (y ∈ B'.punct ∨ _) ↔ (y ∈ B.punct ∨ _); rw [hp]) (mem_pts_ends (α := α) (x := y)).symm)
  have key : (Cᶜ).indicator e.down.1 ∈ α'.mu δ 0 := by
    refine mem_along_of_local (W := α.ends δ) (u := α.data.u) e.down.2 (fun y hy => ?_) fun y => ?_
    · by_cases h1 : y ∈ C
      · exact compl_ind_mem h1 _
      · exact (compl_ind_notMem h1 _).trans (e.down.2.1.zero y ((hpt y).1 hy))
    · by_cases h1 : y ∈ C
      · refine Or.inl ?_
        filter_upwards [hC.isOpen.mem_nhds h1] with z hz using compl_ind_mem hz _
      · refine Or.inr ⟨id, ⟨Eventually.of_forall fun z => ⟨ContinuousLinearMap.id ℝ E2, hasMFDerivAt_id z, fun v => rfl⟩, univ, univ_mem, injective_id.injOn⟩, (hpt y).symm, fun _ => ?_, ?_, ?_⟩
        · change (δ.δ 0).δ (B.orbit y) = (δ.δ 0).δ (B'.orbit y)
          rw [ho]
        · filter_upwards [hC.compl.isOpen.mem_nhds h1] with z hz _ using hu z hz
        · filter_upwards [hC.compl.isOpen.mem_nhds h1] with z hz
          refine (compl_ind_notMem hz _).trans ?_
          have h2 : tm S S id z = ContinuousLinearMap.id ℝ E2 := mfderiv_id
          exact (ContinuousLinearMap.comp_id _).symm.trans (congrArg (fun L : E2 →L[ℝ] E2 => (e.down.1 z).comp L) h2.symm)
  exact ⟨ULift.up ⟨_, key⟩, fun y => ⟨fun hy => compl_ind_mem hy _, fun hy => compl_ind_notMem hy _⟩⟩

/-- The form of `repl q α` which is `e` off the marked sphere, and `0` on it. -/
theorem exists_replForm (q : Q) (e : α.Forms) : ∃ e' : (repl q α).Forms, ∀ y : α.dom.S, (y ∈ α.replSet → e'.down.1 y = 0) ∧ (y ∉ α.replSet → e'.down.1 y = e.down.1 y) :=
  exists_form_off (B := α.data) (B' := α.data.constOn α.replSet α.replLevel q) (h := α.isBuilding) (h' := (repl q α).isBuilding) isClopen_replSet rfl rfl (fun _ hy => BuildingData.constOn_u_notMem hy) e

/-- The form of `α` which is `e'` off the marked sphere, and `0` on it. -/
theorem exists_form_of_repl (e' : (repl q α).Forms) : ∃ e : α.Forms, ∀ y : α.dom.S, (y ∈ α.replSet → e.down.1 y = 0) ∧ (y ∉ α.replSet → e.down.1 y = e'.down.1 y) :=
  exists_form_off (B := α.data.constOn α.replSet α.replLevel q) (B' := α.data) (h := (repl q α).isBuilding) (h' := α.isBuilding) isClopen_replSet rfl rfl (fun _ hy => (BuildingData.constOn_u_notMem hy).symm) e'

/-- Forms on equal data with the same values have the same class. -/
theorem formClass_data_congr {S : NodedSurface} {B B' : BuildingData H S} {h : B.IsBuilding 3 (δ.δ 0).δ} {h' : B'.IsBuilding 3 (δ.δ 0).δ} (hB : B = B') {e : (⟨S, B, h⟩ : Building H 3 (δ.δ 0).δ).Forms} {e' : (⟨S, B', h'⟩ : Building H 3 (δ.δ 0).δ).Forms}
    (he : ∀ y : S.S, e.down.1 y = e'.down.1 y) : formClass (⟨S, B, h⟩ : Building H 3 (δ.δ 0).δ) e = formClass ⟨S, B', h'⟩ e' := by
  subst hB
  exact congrArg _ (ULift.ext _ _ (Subtype.ext (funext he)))

theorem repl_data_of_marked (h : α.IsMarked) : (repl q α).data = (α.setSphere h q).data := by
  change α.data.constOn α.replSet α.replLevel q = α.data.constOn α.sphereSet (α.sphereLevel h) q
  rw [replSet_of_marked h, replLevel_of_marked h]

theorem repl_data_of_not (h : ¬ α.IsMarked) : (repl q α).data = α.data := BuildingData.constOn_of_empty (replSet_of_not h)

open Classical in
/-- **The functor `Λ ∘ r_q`** in terms of `repl q α`. -/
theorem viaSphere_repl (Λ : FormSpace δ → ℚ≥0) {e : α.Forms} {e' : (repl q α).Forms} (he : ∀ y : α.dom.S, (y ∈ α.replSet → e'.down.1 y = 0) ∧ (y ∉ α.replSet → e'.down.1 y = e.down.1 y)) :
    viaSphere q Λ (formClass α e) = if ∀ y ∈ α.replSet, e.down.1 y = 0 then Λ (formClass (repl q α) e') else 0 := by
  by_cases h : α.IsMarked
  · have h1 : SphereZero e ↔ ∀ y ∈ α.replSet, e.down.1 y = 0 := by
      rw [sphereZero_iff, replSet_of_marked h]
      exact ⟨fun h1 y ⟨x, hx, hy⟩ => h1 x hx y hy, fun h1 x hx y hy => h1 y ⟨x, hx, hy⟩⟩
    rw [viaSphere_formClass h]
    refine if_congr h1 (congrArg Λ ?_) rfl
    refine formClass_data_congr (h := (α.setSphere h q).isBuilding) (h' := (repl q α).isBuilding) (repl_data_of_marked h).symm fun y => ?_
    by_cases hy : y ∈ α.sphereSet
    · exact (setSphereForm_mem h e hy).trans ((he y).1 ⟨h, hy⟩).symm
    · exact (setSphereForm_notMem h e hy).trans ((he y).2 fun h2 => hy h2.2).symm
  · rw [viaSphere_of_not_isMarked h, if_pos fun y hy => absurd hy.1 h]
    exact congrArg Λ (formClass_data_congr (h := α.isBuilding) (h' := (repl q α).isBuilding) (repl_data_of_not h).symm fun y => ((he y).2 fun h2 => h h2.1).symm)

/-- **The discs `d ∘ r_q`** in terms of `repl q α`. -/
theorem discVia_repl (d : DiscFam δ) (α : Building H 3 (δ.δ 0).δ) (ζ : α.dom.S) : discVia q d α ζ = d (repl q α) ζ := by
  have key : ∀ {S : NodedSurface} {B B' : BuildingData H S} {h : B.IsBuilding 3 (δ.δ 0).δ} {h' : B'.IsBuilding 3 (δ.δ 0).δ} (_ : B = B') (ζ : S.S), d ⟨S, B, h⟩ ζ = d ⟨S, B', h'⟩ ζ := fun e ζ => by subst e; rfl
  by_cases h : α.IsMarked
  · exact (congrFun (discVia_apply q d h) ζ).trans (key (h := (α.setSphere h q).isBuilding) (h' := (repl q α).isBuilding) (repl_data_of_marked h).symm ζ)
  · exact (congrFun (dif_neg h : discVia q d α = d α) ζ).trans (key (h := α.isBuilding) (h' := (repl q α).isBuilding) (repl_data_of_not h).symm ζ)

end Forms

/-! ## 2. The core forms -/

section Core

variable {K : Type} [Fintype K] {L : ℝ} {d d' : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} {q : Q}
  {D : Decomposition stdRho L d β α} {D₁ : Decomposition stdRho L d' (fun b => repl q (β b)) (repl q α)}

/-- The core of `repl q β_b` is the core of `β_b`. -/
theorem core_repl (h1 : D₁.φ = D.φ) (b : K) : D₁.core b = D.core b := by
  have h2 : D₁.core b = {y | ∀ e ∈ freeEnds β, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D₁.φ).D e → Real.exp (-2 * Real.pi * L) ≤ ‖(endDiscs D₁.φ).h e ⟨b, y⟩‖} := rfl
  rw [h2, h1]; rfl

/-- **The collar formula for `α` and for the building with a constant marked sphere.** If the values of the pieces do not depend on the map on the marked sphere, and vanish for forms which are not `0` on it, then the same holds for `α`. -/
theorem collarValue_repl (hD : D.IsExact N) (hL : 0 < L) (hα : α.IsMarked) (hβ : ∀ b, (β b).IsMarked ∨ (β b).data.mark = ∅) (h0 : D₁.Θ = D.Θ) (h1 : D₁.φ = D.φ) {Λb : K → FormSpace δ → ℚ≥0} (hΛ : ∀ b, ∀ e : (β b).Forms, viaSphere q (Λb b) (formClass (β b) e) = Λb b (formClass (β b) e))
    {Λ : FormSpace δ → ℚ≥0} {e : α.Forms} {x : ℚ≥0} (hx : D.IsCollarValue Λb e x) (h' : ∀ e' : (repl q α).Forms, D₁.IsCollarValue Λb e' (Λ (formClass (repl q α) e'))) : x = viaSphere q Λ (formClass α e) := by
  classical
  obtain ⟨e', he'⟩ := exists_replForm q e
  have hcore : ∀ b, ∀ y ∈ (β b).replSet, y ∈ D.core b := fun b y hy c hc hp => absurd hp (Decomposition.notMem_disc isClopen_replSet (fun _ => notMem_punct_of_replSet) hy hc)
  have hmem : ∀ b, ∀ y ∈ D.core b, (D.Θ ⟨b, y⟩ ∈ α.replSet ↔ y ∈ (β b).replSet) := fun b y hy => hD.mem_replSet_iff hL hα hβ (D.core_shallow (by linarith) hy)
  rw [viaSphere_repl Λ he']
  by_cases hz : ∀ y ∈ α.replSet, e.down.1 y = 0
  · rw [if_pos hz]
    have ee : ∀ y : α.dom.S, e'.down.1 y = e.down.1 y := fun y => by
      by_cases hy : y ∈ α.replSet
      · rw [(he' y).1 hy, hz y hy]
      · exact (he' y).2 hy
    by_cases hex : ∃ eb, D.IsCoreForm e eb
    · obtain ⟨eb, heb⟩ := hex
      have hz' : ∀ b, ∀ y ∈ (β b).replSet, (eb b).down.1 y = 0 := fun b y hy => ContinuousLinearMap.ext fun v => by
        have h2 := heb.core b y (hcore b y hy) v
        have h3 : e.eval (D.Θ ⟨b, y⟩) (tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y v) = 0 := congrArg (fun A : E2 →L[ℝ] ℝ × E => A _) (hz _ ((hmem b y (hcore b y hy)).2 hy))
        exact h2.trans h3
      choose eb' heb' using fun b => exists_replForm q (eb b)
      have e1 : ∀ b, ∀ y : (β b).dom.S, (eb' b).down.1 y = (eb b).down.1 y := fun b y => by
        by_cases hy : y ∈ (β b).replSet
        · rw [(heb' b y).1 hy, hz' b y hy]
        · exact (heb' b y).2 hy
      have hc' : D₁.IsCoreForm e' eb' :=
        { core := fun b y hy v => by
            rw [core_repl h1] at hy
            rw [h0]
            exact (congrArg (fun A : E2 →L[ℝ] ℝ × E => A v) (e1 b y)).trans ((heb.core b y hy v).trans (congrArg (fun A : E2 →L[ℝ] ℝ × E => A _) (ee _)).symm)
          zero := fun b y hy v => by
            rw [core_repl h1] at hy
            exact (congrArg (fun A : E2 →L[ℝ] ℝ × E => A v) (e1 b y)).trans (heb.zero b y hy v)
          off := fun x hx v => by
            refine (congrArg (fun A : E2 →L[ℝ] ℝ × E => A v) (ee x)).trans (heb.off x (fun b y hy => ?_) v)
            have h2 := hx b y (by rw [core_repl h1]; exact hy)
            rwa [h0] at h2 }
      rw [hx.1 eb heb, (h' e').1 eb' hc']
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [← hΛ b (eb b), viaSphere_repl (Λb b) (heb' b), if_pos (hz' b)]
    · rw [hx.2 hex, (h' e').2 fun ⟨eb', heb'⟩ => hex ?_]
      choose eb heb using fun b => exists_form_of_repl (eb' b)
      have hz' : ∀ b, ∀ y ∈ (β b).replSet, (eb' b).down.1 y = 0 := fun b y hy => ContinuousLinearMap.ext fun v => by
        have h2 := heb'.core b y (by rw [core_repl h1]; exact hcore b y hy) v
        rw [h0] at h2
        exact h2.trans (congrArg (fun A : E2 →L[ℝ] ℝ × E => A _) ((he' _).1 ((hmem b y (hcore b y hy)).2 hy)))
      have e1 : ∀ b, ∀ y : (β b).dom.S, (eb b).down.1 y = (eb' b).down.1 y := fun b y => by
        by_cases hy : y ∈ (β b).replSet
        · rw [(heb b y).1 hy, hz' b y hy]
        · exact (heb b y).2 hy
      exact ⟨eb,
        { core := fun b y hy v => by
            have h2 := heb'.core b y (by rw [core_repl h1]; exact hy) v
            rw [h0] at h2
            exact (congrArg (fun A : E2 →L[ℝ] ℝ × E => A v) (e1 b y)).trans (h2.trans (congrArg (fun A : E2 →L[ℝ] ℝ × E => A _) (ee _)))
          zero := fun b y hy v => (congrArg (fun A : E2 →L[ℝ] ℝ × E => A v) (e1 b y)).trans (heb'.zero b y (by rw [core_repl h1]; exact hy) v)
          off := fun x hx v => by
            refine (congrArg (fun A : E2 →L[ℝ] ℝ × E => A v) (ee x)).symm.trans (heb'.off x (fun b y hy => ?_) v)
            rw [core_repl h1] at hy
            rw [h0]; exact hx b y hy }⟩
  · rw [if_neg hz]
    by_cases hex : ∃ eb, D.IsCoreForm e eb
    · obtain ⟨eb, heb⟩ := hex
      rw [hx.1 eb heb]
      push Not at hz
      obtain ⟨y, hy, hne⟩ := hz
      obtain ⟨x, hxm⟩ := hα.nonempty_mark
      obtain ⟨b, z, hzm, -⟩ := (hD.mark x).1 hxm
      have hb : (β b).IsMarked := (hβ b).resolve_right fun h2 => by rw [h2] at hzm; exact hzm
      have h2 := hy.2
      rw [← hD.image_sphereSet hL hα hb] at h2
      obtain ⟨w, hw, rfl⟩ := h2
      have hw' : w ∈ (β b).replSet := ⟨hb, hw⟩
      refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      obtain ⟨eb', heb'⟩ := exists_replForm q (eb b)
      rw [← hΛ b (eb b), viaSphere_repl (Λb b) heb', if_neg]
      intro h3
      refine hne (ContinuousLinearMap.ext fun v => ?_)
      obtain ⟨v', rfl⟩ := (hD.isLocalHolIso hL (D.core_shallow (by linarith) (hcore b w hw'))).tm_surjective v
      exact (heb.core b w (hcore b w hw') v').symm.trans (congrArg (fun A : E2 →L[ℝ] ℝ × E => A v') (h3 w hw'))
    · exact hx.2 hex

/-- **Discs which are carried by a decomposition and by its replacement** agree at the free punctures. -/
theorem discs_repl (hD : D.IsExact N) (h0 : D₁.Θ = D.Θ) (hP : D₁.𝔓 = D.𝔓) (hd : ∀ b, ∀ ζ ∈ (β b).data.neg ∪ (β b).data.pos, d' b (repl q (β b)) ζ = d b (β b) ζ) {d₁ d₂ : DiscFam δ} (h₁ : D.CarriesDiscs d₁) (h₂ : D₁.CarriesDiscs d₂)
    (c₁ : ∀ x ∈ α.data.neg ∪ α.data.pos, α.data.IsTrivialCyl x → IsCylDisc α x (d₁ α x)) (c₂ : ∀ x ∈ α.data.neg ∪ α.data.pos, α.data.IsTrivialCyl x → IsCylDisc α x (d₂ (repl q α) x)) : ∀ x ∈ α.data.neg ∪ α.data.pos, d₁ α x = d₂ (repl q α) x := by
  intro x hx
  by_cases hc : α.data.IsTrivialCyl x
  · exact (c₁ x hx hc).unique hx hc (c₂ x hx hc)
  obtain ⟨⟨b, ζ⟩, h1, h2, rfl⟩ := hD.exists_end hx hc
  obtain ⟨h, h', a1, a2, a3⟩ := h₁ b ζ h1 h2 hx
  have h4 := h₂ b ζ h1 (by rw [hP]; exact h2)
  rw [h0] at h4
  obtain ⟨k, k', b1, b2, b3⟩ := h4 hx
  obtain ⟨c, hc, e1⟩ := DiscAt.mk_eq.1 (a1.symm.trans ((hd b ζ h1).symm.trans b1))
  refine a2.trans (Eq.trans ?_ b2.symm)
  refine DiscAt.mk_eq.2 ⟨c, hc, D.eventually_of_Θ h1 h2 (P := fun z => h'.1 z = c * k'.1 z) ?_⟩
  filter_upwards [a3, b3, e1] with y q1 q2 q3
  exact q1.trans (q3.trans (congrArg (c * ·) q2).symm)

end Core

/-! ## 3. Pairs of decompositions near a building -/

section Pair

variable {p : Building H 3 (δ.δ 0).δ}

/-- **A decomposition near `γ` with the property `G`, whose replacement is equivalent to a decomposition of `repl q γ` with the property `G'`.** The parts are those of a partition `P` of `p`. The buildings `β_b` of the first decomposition lie in the sets `V_b`. -/
def PairAt [P : p.Partition] (q : Q) (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ))
    (G G' : ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}, Decomposition stdRho L db β α → Prop) (γ : Building H 3 (δ.δ 0).δ) : Prop :=
  ∃ (L : ℝ) (α : Building H 3 (δ.δ 0).δ) (_ : Building.Iso α γ) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)) (D : Decomposition stdRho L db β α) (D₁ : Decomposition stdRho L db (fun b => repl q (β b)) (repl q α))
    (α' : Building H 3 (δ.δ 0).δ) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (N' : ∀ b, ∀ x : (β' b).dom.S, Set (CoordAt (β' b).dom x)) (D' : Decomposition stdRho L db β' α') (Ξ : Building.Iso α' (repl q α)) (F : ∀ b, (β' b).dom.Iso (repl q (β b)).dom),
    0 < L ∧ α.IsMarked ∧ D.IsExact N ∧ G D ∧ (∀ b, β b ∈ V b) ∧ D₁.IsExact N ∧ D₁.Θ = D.Θ ∧ D₁.φ = D.φ ∧ D₁.𝔓 = D.𝔓 ∧ D'.IsExact N' ∧ G' D' ∧ D'.SurfaceIso D₁ Ξ F ∧
      (∀ e ∈ freeEnds β', (⟨e.1, (F e.1).φ e.2⟩ : Σ b, (repl q (β b)).dom.S) ∉ D₁.𝔓.A → e ∉ D'.𝔓.A) ∧ Nonempty (D'.Equiv D₁ Ξ)

variable [P : p.Partition] {q : Q} {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {γ : Building H 3 (δ.δ 0).δ}

/-- **The values of the collar formula** at `γ` and at `repl q γ`. -/
theorem PairAt.collar {Λb : p.floorPieces → FormSpace δ → ℚ≥0} {Λ₁ Λ : FormSpace δ → ℚ≥0} (h : PairAt q db V (fun {_ _ α} D => ∀ e : α.Forms, D.IsCollarValue Λb e (Λ₁ (formClass α e))) (fun {_ _ α} D => ∀ e : α.Forms, D.IsCollarValue Λb e (Λ (formClass α e))) γ)
    (hV : ∀ b, ∀ β ∈ V b, β.IsMarked ∨ β.data.mark = ∅) (hΛ : ∀ b, ∀ β ∈ V b, ∀ e : β.Forms, viaSphere q (Λb b) (formClass β e) = Λb b (formClass β e)) (e : γ.Forms) : Λ₁ (formClass γ e) = viaSphere q Λ (formClass γ e) := by
  obtain ⟨L, α, Ψ, β, N, D, D₁, α', β', N', D', Ξ, F, hL, hα, hD, hG, hβ, hD₁, h0, h1, hP, hD', hG', T, hA, ⟨T'⟩⟩ := h
  have h2 : ∀ e' : (repl q α).Forms, D₁.IsCollarValue Λb e' (Λ (formClass (repl q α) e')) := fun e' => by
    have h3 := T'.isCollarValue (hD'.mdifferentiableAt hL.le) (hD₁.mdifferentiableAt hL.le) (hG' (Ξ.symm.actCLE e'))
    have h4 : Ξ.actCLE (Ξ.symm.actCLE e') = e' := by
      rw [← Building.Iso.actCLE_trans, show Ξ.symm.trans Ξ = Building.Iso.refl _ from Building.Iso.ext (by ext x; exact Ξ.φ.φ_symm_apply x), Building.Iso.actCLE_refl]
    rwa [h4, formClass_iso] at h3
  have h3 := collarValue_repl hD hL hα (fun b => hV b _ (hβ b)) h0 h1 (fun b => hΛ b _ (hβ b)) (hG (Ψ.symm.actCLE e)) h2
  rwa [formClass_iso] at h3

/-- **The discs** at `γ` and at `repl q γ`. -/
theorem PairAt.discs {d₁ d' : DiscFam δ} (h : PairAt q db V (fun {_ _ α} D => D.CarriesDiscs d₁ ∧ ∀ x ∈ α.data.neg ∪ α.data.pos, α.data.IsTrivialCyl x → IsCylDisc α x (d₁ α x)) (fun {_ _ α} D => D.CarriesDiscs d' ∧ ∀ x ∈ α.data.neg ∪ α.data.pos, α.data.IsTrivialCyl x → IsCylDisc α x (d' α x)) γ)
    (hd : ∀ b, ∀ β ∈ V b, ∀ ζ ∈ β.data.neg ∪ β.data.pos, db b (repl q β) ζ = db b β ζ) {W W' : Set (Building H 3 (δ.δ 0).δ)} (hW : Natural W d₁) (hγ : γ ∈ W) (hW' : Natural W' d') (hWi' : IsoInvariant W') (hγ' : repl q γ ∈ W') :
    ∀ ζ ∈ γ.data.neg ∪ γ.data.pos, d₁ γ ζ = d' (repl q γ) ζ := by
  obtain ⟨L, α, Ψ, β, N, D, D₁, α', β', N', D', Ξ, F, hL, hα, hD, hG, hβ, hD₁, h0, h1, hP, hD', hG', T, hA, -⟩ := h
  have hα' : repl q α ∈ W' := hWi' _ _ ⟨Ψ.symm.repl q⟩ hγ'
  have h2 : D₁.CarriesDiscs d' := T.carriesDiscs hL hA hW' hα' hG'.1
  have h3 : ∀ x ∈ α.data.neg ∪ α.data.pos, α.data.IsTrivialCyl x → IsCylDisc α x (d' (repl q α) x) := fun x hx hc => by
    have h4 : IsCylDisc (repl q α) x (d' (repl q α) x) := by
      rw [← hW' _ _ Ξ.symm hα' x hx]
      exact (hG'.2 _ ((Ξ.symm.mem_free x).2 hx) ((Building.isTrivialCyl_iso Ξ.symm x).2 ((repl_isTrivialCyl (α := α) (q := q) x).2 hc))).pull Ξ.symm
    exact h4
  have h5 := discs_repl hD h0 hP (fun b => hd b _ (hβ b)) hG.1 h2 hG.2 h3
  intro ζ hζ
  have h6 := hW _ _ Ψ.symm hγ ζ hζ
  have h7 := hW' _ _ (Ψ.symm.repl q) hγ' ζ hζ
  rw [← h6, ← h7, h5 _ ((Ψ.symm.mem_free ζ).2 hζ)]
  rfl

end Pair

end SFT
