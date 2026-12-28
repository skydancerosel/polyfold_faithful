import SFT.Invariance.SphereStep
import SFT.Invariance.SpherePairNear

/-!
# The collar formula and the coherence for `Λ ∘ r_q` and `d ∘ r_q`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 15.

Let `p` be a product of solutions of the earlier data for the key `(block, b)`, and let the earlier blocks satisfy `BlockInv`.

* `exists_pieceSets`: at every piece of `p` there are sets on which the discs and the values of the earlier data do not depend on the map on the marked sphere.
* `exists_nhds_pairAt`: the decompositions of the buildings near `p` and of the buildings with a constant marked sphere correspond to each other.
* **`isCollar_viaSphere`**: if `Λ` satisfies the collar formula at `r_q(p)`, then `Λ ∘ r_q` satisfies it at `p`.
* **`isCoherent_discVia`**: if `d'` is coherent at `r_q(p)`, then `d' ∘ r_q` is coherent at `p`.
* **`viaSphereStep_of_isOver`**: the statement `ViaSphereStep`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization StrongBundle

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

attribute [local instance] markedDataKeys

variable {R : CRRep δ} {𝒟 : Position × BClass H → ClassData δ} {b : BClass H} {q : Q} {p : Building H 3 (δ.δ 0).δ}

theorem _root_.SFT.Perturbation.IsLevelOpen.inter' {V W : Set (Building H 3 (δ.δ 0).δ)} (hV : IsLevelOpen V) (hW : IsLevelOpen W) : IsLevelOpen (V ∩ W) :=
  ⟨fun α β h hα => ⟨hV.invariant α β h hα.1, hW.invariant α β h hα.2⟩, fun X hX => by
    filter_upwards [hV.near X hX.1, hW.near X hX.2] with x h1 h2 hx using ⟨h1 hx, h2 hx⟩⟩

/-- The key of a part of `γ`, for a partition `P`. -/
def partKey (γ : Building H 3 (δ.δ 0).δ) (P : γ.Partition) (c : P.idx) : Position × BClass H := (.of γ.sphereFloor (γ.data.floor (P.base c)), (letI := P; γ.piece c).cls)

/-- The collar formula for a partition `P`. -/
def CollarFor (𝒟 : Position × BClass H → ClassData δ) (γ : Building H 3 (δ.δ 0).δ) (P : γ.Partition) (Λ : FormSpace δ → ℚ≥0) : Prop :=
  letI := P; IsCollarAt stdRho γ (fun c => (𝒟 (partKey γ P c)).d) (fun c => (𝒟 (partKey γ P c)).Λ) Λ

/-- The coherence for a partition `P`. -/
def CoherentFor (𝒟 : Position × BClass H → ClassData δ) (γ : Building H 3 (δ.δ 0).δ) (P : γ.Partition) (d : DiscFam δ) : Prop :=
  letI := P; IsCoherentAt stdRho γ (fun c => (𝒟 (partKey γ P c)).d) d

theorem isCollar_iff_for {Λ : FormSpace δ → ℚ≥0} : IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p Λ ↔ CollarFor 𝒟 p p.blockPartition Λ := Iff.rfl

theorem isCoherent_iff_for {d : DiscFam δ} : IsCoherent stdRho 𝒟 ((.block, b) : Position × BClass H) p d ↔ CoherentFor 𝒟 p p.blockPartition d := Iff.rfl

/-- The class of the building with a constant marked sphere. -/
theorem cls_repl (q : Q) (α : Building H 3 (δ.δ 0).δ) : (repl q α).cls = α.cls := by
  by_cases h : α.IsMarked
  · rw [repl_of_marked h]; exact cls_setSphere h q
  · rw [repl_of_not h]

theorem partKey_repl (hp : p.IsMarked) (c : p.blockPartition.idx) : partKey (repl q p) (p.blockPartition.repl q) c = partKey p p.blockPartition c :=
  Prod.ext rfl ((congrArg Building.cls (piece_repl hp q c)).trans (cls_repl q _))

/-- **The pieces of a product of solutions.** Near every piece there are a set `V` and a set `V'` on which the earlier discs are fields of discs, so that for `β ∈ V` the building with the constant marked sphere lies in `V'` and has the same discs and the same values. -/
theorem exists_pieceSets (hc : ModuliCompact δ) (hE : EarlierGood R stdRho 𝒟 ((Position.block, b) : Position × BClass H)) (hI : EarlierInv R 𝒟 b) {t : ℝ} (hp : p.IsMarked) (hs : (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H)) (q : Q) (c : p.blockPartition.idx) :
    ∃ V V' : Set (Building H 3 (δ.δ 0).δ), IsDiscField V (𝒟 (partKey p p.blockPartition c)).d ∧ (letI := p.blockPartition; p.piece c) ∈ V ∧ IsDiscField V' (𝒟 (partKey p p.blockPartition c)).d ∧ (∀ β ∈ V, β.IsMarked ∨ β.data.mark = ∅) ∧ (∀ β ∈ V, repl q β ∈ V') ∧
      (∀ β ∈ V, ∀ ζ ∈ β.data.neg ∪ β.data.pos, (𝒟 (partKey p p.blockPartition c)).d (repl q β) ζ = (𝒟 (partKey p p.blockPartition c)).d β ζ) ∧
      ∀ β ∈ V, ∀ e : β.Forms, viaSphere q (𝒟 (partKey p p.blockPartition c)).Λ (formClass β e) = (𝒟 (partKey p p.blockPartition c)).Λ (formClass β e) := by
  have h0 : ¬ (markedDataKeys δ).IsEmpty (partKey p p.blockPartition c) ∧ DataKeys.Lt δ (partKey p p.blockPartition c) ((.block, b) : Position × BClass H) ∧ IsGood R stdRho 𝒟 (partKey p p.blockPartition c) := hE.isGood_piece hc hs c
  obtain ⟨h1, h2, h3⟩ := h0
  obtain ⟨m1, m2, -, m4⟩ := mem_prodSols.1 hs
  have hsol : (buildingClass δ (letI := p.blockPartition; p.piece c), t) ∈ (𝒟 (partKey p p.blockPartition c)).sols := m4 c
  cases c with
  | none =>
    have e1 : partKey p p.blockPartition none = (.block, (letI := p.blockPartition; p.piece (none : p.blockPartition.idx)).cls) := Prod.ext (Position.of_eq_block.2 floor_base_none) rfl
    rw [e1] at h1 h2 h3 hsol ⊢
    have hB := hI _ h1 h2
    obtain ⟨W, w1, w2, w3⟩ := hB.discsFree
    have hO := isLevelOpen_buildingClass R h3.isOpen_Up
    refine ⟨W ∩ {α | buildingClass δ α ∈ _}, W, w1.mono (w1.toIsLevelOpen.inter' hO) inter_subset_left, ⟨w2 _ ⟨_, hsol, rfl⟩ (Nat.sub_self _), h3.sub hsol.1⟩, w1, ?_, ?_, ?_, ?_⟩
    · exact fun β hβ => .inl (mem_markedSet.1 (hB.free.sub hβ.2))
    · intro β hβ
      have hm := mem_markedSet.1 (hB.free.sub hβ.2)
      rw [repl_of_marked hm]; exact (w3 β hβ.1 hm q).1
    · intro β hβ ζ hζ
      have hm := mem_markedSet.1 (hB.free.sub hβ.2)
      exact (discVia_repl (q := q) _ β ζ).symm.trans ((congrFun (discVia_apply q _ hm) ζ).trans ((w3 β hβ.1 hm q).2 ζ hζ))
    · exact fun β hβ e => hB.free.value _ (by rw [formBase_formClass]; exact hβ.2) q
  | some c =>
    obtain ⟨W, w1, w2⟩ := h3.disc (DataKeys.free_key ((.block, b) : Position × BClass H) p m1 (some c))
    have hm0 : (letI := p.blockPartition; p.piece (some c : p.blockPartition.idx)).data.mark = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have hq := p.blockPartition.isPart (some c)
      exact disjoint_left.1 ((p.blockPartition.disjoint (Option.some_ne_none c)).mono_right hp.sphereSet_subset) (p.dom.incl_mem hq.clopen y) (mark_subset_sphereSet (((agree_part hq).mark y).2 hy))
    have hO := isLevelOpen_buildingClass R (isClopen_classSet (δ := δ) (letI := p.blockPartition; p.piece (some c : p.blockPartition.idx)).cls).isOpen
    have hmark : ∀ β : Building H 3 (δ.δ 0).δ, buildingClass δ β ∈ classSet δ (letI := p.blockPartition; p.piece (some c : p.blockPartition.idx)).cls → β.data.mark = ∅ := fun β hβ => by
      have h5 : β.inv.1.2.2 = 0 := by
        rw [← Building.inv_cls, mem_classSet_iff.1 hβ, Building.inv_cls, ncard_mark, hm0, ncard_empty]
      rw [ncard_mark] at h5
      exact (ncard_eq_zero β.isBuilding.finite_mark).1 h5
    have hnot : ∀ β : Building H 3 (δ.δ 0).δ, β.data.mark = ∅ → ¬ β.IsMarked := fun β hβ h => by
      obtain ⟨x, hx⟩ := h.nonempty_mark
      rw [hβ] at hx; exact hx
    refine ⟨W ∩ {α | buildingClass δ α ∈ _}, W, w1.mono (w1.toIsLevelOpen.inter' hO) inter_subset_left, ⟨w2 _ ⟨_, hsol, rfl⟩, mem_classSet_iff.2 rfl⟩, w1, ?_, ?_, ?_, ?_⟩
    · exact fun β hβ => .inr (hmark β hβ.2)
    · intro β hβ
      rw [repl_of_not (hnot β (hmark β hβ.2))]; exact hβ.1
    · intro β hβ ζ _
      exact (discVia_repl (q := q) _ β ζ).symm.trans (congrFun (dif_neg (hnot β (hmark β hβ.2))) ζ)
    · exact fun β hβ e => viaSphere_of_not_isMarked (hnot β (hmark β hβ.2)) e

/-- **The decompositions of the buildings near `p` and of the buildings with a constant marked sphere** correspond to each other. -/
theorem exists_nhds_pairAt {P : p.Partition} {db : P.idx → DiscFam δ} {V V' : P.idx → Set (Building H 3 (δ.δ 0).δ)} {G G' : ∀ {L : ℝ} {β : P.idx → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}, Decomposition stdRho L db β α → Prop}
    (hp : p.IsMarked) (hpq : ∀ b, (letI := P.repl q; (repl q p).piece b) = repl q (p.piece b)) (hV : ∀ b, IsDiscField (V b) (db b)) (hVp : ∀ b, p.piece b ∈ V b) (hV' : ∀ b, IsDiscField (V' b) (db b))
    (hm : ∀ b, ∀ β ∈ V b, β.IsMarked ∨ β.data.mark = ∅) (hVV : ∀ b, ∀ β ∈ V b, repl q β ∈ V' b) (hd : ∀ b, ∀ β ∈ V b, ∀ ζ ∈ β.data.neg ∪ β.data.pos, db b (repl q β) ζ = db b β ζ)
    (h : NearDecompositionId stdRho p db G) (h' : letI := P.repl q; NearDecompositionId stdRho (repl q p) db G') : ∃ M : Set (BldSpace δ), IsOpen M ∧ buildingClass δ p ∈ M ∧ ∀ γ : Building H 3 (δ.δ 0).δ, buildingClass δ γ ∈ M → PairAt q db V G G' γ := by
  obtain ⟨Y⟩ := exists_replChart q p
  obtain ⟨r, r1, r2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_pairAt hp hpq hV hVp hV' (fun b => hVV b _ (hVp b)) hm hVV hd h h' Y)
  obtain ⟨M, m1, m2, m3⟩ := ChartData.exists_nhds_ball Y.full r1
  refine ⟨M, m1, by rwa [buildingClass_eq.2 ⟨Y.Φ⟩], fun γ hγ => ?_⟩
  obtain ⟨x, hx, h8, ⟨f⟩⟩ := m3 γ hγ
  obtain ⟨L, α, Ψ, rest⟩ := r2 x h8 hx
  exact ⟨L, α, Ψ.trans f.symm, rest⟩

/-- **The collar formula for `Λ ∘ r_q`.** -/
theorem isCollar_viaSphere (hn : 2 ≤ n) (hc : ModuliCompact δ) (hE : EarlierGood R stdRho 𝒟 ((Position.block, b) : Position × BClass H)) (hI : EarlierInv R 𝒟 b) (hp : p.IsMarked) {t : ℝ} (hs : (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H)) (q : Q)
    {Λ : FormSpace δ → ℚ≥0} (h : IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) (p.setSphere hp q) Λ) : IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p (viaSphere q Λ) := by
  obtain ⟨-, Λ₁, -, -, -, -, a5, -⟩ := exists_collar_all (stepStatements_marked hn R) hc hE
  have h1 := (a5 p t hs).1
  rw [← repl_of_marked hp, isCollar_iff_for, blockPartition_repl] at h
  have h2 : letI := p.blockPartition.repl q; IsCollarAt stdRho (repl q p) (fun c => (𝒟 (partKey p p.blockPartition c)).d) (fun c => (𝒟 (partKey p p.blockPartition c)).Λ) Λ := by
    have h3 := h
    unfold CollarFor at h3
    simp only [partKey_repl hp] at h3
    exact h3
  choose V V' v1 v2 v3 v4 v5 v6 v7 using exists_pieceSets hc hE hI hp hs q
  obtain ⟨M, m1, m2, m3⟩ := exists_nhds_pairAt (P := p.blockPartition) hp (piece_repl hp q) v1 v2 v3 v4 v5 v6 h1 h2
  refine h1.congr m1 m2 fun w hw => ?_
  obtain ⟨γ, e, rfl⟩ := exists_formClass w
  let _ := p.blockPartition
  exact ((m3 γ (by rwa [formBase_formClass] at hw)).collar v4 v7 e).symm

/-- **The coherence of `d' ∘ r_q`.** -/
theorem isCoherent_discVia (hn : 2 ≤ n) (hc : ModuliCompact δ) (hE : EarlierGood R stdRho 𝒟 ((Position.block, b) : Position × BClass H)) (hI : EarlierInv R 𝒟 b) (hp : p.IsMarked) {t : ℝ} (hs : (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H)) (q : Q)
    {W : Set (Building H 3 (δ.δ 0).δ)} {d' : DiscFam δ} (hW : IsDiscField W d') (hpW : p.setSphere hp q ∈ W) (h : IsCoherent stdRho 𝒟 ((.block, b) : Position × BClass H) (p.setSphere hp q) d') : IsCoherent stdRho 𝒟 ((.block, b) : Position × BClass H) p (discVia q d') := by
  have I := stepStatements_marked (δ := δ) hn R
  obtain ⟨W₁, d₁, w1, w2, w3⟩ := I.discs hc 𝒟 ((Position.block, b) : Position × BClass H) hE (Or.inl rfl) _ ((I.compact hc 𝒟 _ hE).image continuous_fst) (by
      rintro _ ⟨⟨z, s⟩, hz, rfl⟩
      obtain ⟨α, rfl⟩ := exists_buildingClass z
      exact (DataKeys.mem_memSet _ _).2 (mem_prodSols.1 hz).1) Subset.rfl (by
      rintro α ⟨⟨z, s⟩, hz, h1 : z = _⟩ -
      exact ⟨s, h1 ▸ hz⟩)
  have h1 := w3 p t hs
  have hpW₁ : p ∈ W₁ := w2 p ⟨_, hs, rfl⟩
  rw [← repl_of_marked hp] at hpW
  rw [← repl_of_marked hp, isCoherent_iff_for, blockPartition_repl] at h
  have h2 : letI := p.blockPartition.repl q; IsCoherentAt stdRho (repl q p) (fun c => (𝒟 (partKey p p.blockPartition c)).d) d' := by
    have h3 := h
    unfold CoherentFor at h3
    simp only [partKey_repl hp] at h3
    exact h3
  choose V V' v1 v2 v3 v4 v5 v6 v7 using exists_pieceSets hc hE hI hp hs q
  obtain ⟨M, m1, m2, m3⟩ := exists_nhds_pairAt (P := p.blockPartition) hp (piece_repl hp q) v1 v2 v3 v4 v5 v6 h1 h2
  have hM := isLevelOpen_buildingClass R m1
  have hvia := hW.via R q
  let _ := p.blockPartition
  have hpv : p ∈ {α : Building H 3 (δ.δ 0).δ | ∃ h : α.IsMarked, α.setSphere h q ∈ W} := ⟨hp, by rwa [← repl_of_marked hp]⟩
  refine IsCoherentAt.congr w1 hpW₁ hvia hpv (fun X hX ⟨Φ⟩ => ?_) h1
  filter_upwards [hM.near X (hM.invariant _ _ ⟨Φ⟩ m2), w1.near X (w1.invariant _ _ ⟨Φ⟩ hpW₁), hvia.near X (hvia.invariant _ _ ⟨Φ⟩ hpv)] with x x1 x2 x3 hx ζ hζ
  obtain ⟨hm, hx3⟩ := x3 hx
  rw [discVia_repl]
  exact (m3 _ (x1 hx)).discs v6 w1.natural (x2 hx) hW.natural hW.invariant (by rw [repl_of_marked hm]; exact hx3) ζ hζ

end SFT
