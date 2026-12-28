import SFT.Invariance.SphereStepCollar
import SFT.Invariance.SphereContinuous
import SFT.Invariance.SphereRegular
import SFT.Invariance.BlockInvariantsSmall
import SFT.Invariance.HbarHamiltonianTheorem
import SFT.Invariance.BlockUnion

/-!
# The step of the recursion for the classes with at most one component besides the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 15.

For a class `b` with at most two components one of which is the marked sphere, the conditions on the products over the components hold by themselves. So it is sufficient to find data which do not depend on the map on the marked sphere. They are `Λ ∘ r_q` for data `Λ` of the class, where `q` is a regular value of the marked sphere on the solutions with one floor.

* `isBlockDiscsFor_of_one`: the discs of a block with one component besides the sphere.
* `blockInv_of_small`: the conditions `BlockInv` for a class with at most two components.
* `blockStep_of_isEmpty`: the step, if `Q` is empty; there are no buildings.
* **`blockStep_of_small`**: the step `BlockStep R b` for the classes with at most two components.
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

variable {R : CRRep δ} {𝒟 𝒟' : Position × BClass H → ClassData δ} {b : BClass H}

/-! ## 1. The components -/

theorem card_pieceIdx (α : Building H 3 (δ.δ 0).δ) : Nat.card α.dom.PieceIdx = α.cls.numParts := by rw [numParts_cls, card_type_eq]

/-- With at most two components, either there is only the marked sphere, or there is one more component. -/
theorem sphereIdx_cases {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (hb : α.cls.numParts ≤ 2) : (α.cls.numParts = 1 ∧ ∀ i, i = sphereIdx h) ∨ (α.cls.numParts = 2 ∧ ∃ i₀, i₀ ≠ sphereIdx h ∧ ∀ i, i = i₀ ∨ i = sphereIdx h) := by
  have h1 := card_pieceIdx α
  have hf : Finite α.dom.PieceIdx := inferInstance
  have h0 : 0 < Nat.card α.dom.PieceIdx := Nat.card_pos_iff.2 ⟨⟨sphereIdx h⟩, hf⟩
  rcases (by omega : Nat.card α.dom.PieceIdx = 1 ∨ Nat.card α.dom.PieceIdx = 2) with h2 | h2
  · exact .inl ⟨h1 ▸ h2, fun i => (Nat.card_eq_one_iff_unique.1 h2).1.elim i _⟩
  · obtain ⟨x, y, hxy, hu⟩ := Nat.card_eq_two_iff.1 h2
    refine .inr ⟨h1 ▸ h2, ?_⟩
    have h3 : ∀ i, i = x ∨ i = y := fun i => by have := hu.superset (mem_univ i); simpa using this
    rcases h3 (sphereIdx h) with h4 | h4
    · exact ⟨y, fun h5 => hxy (h4.symm.trans h5.symm), fun i => (h3 i).symm.imp_right fun h => h.trans h4.symm⟩
    · exact ⟨x, fun h5 => hxy (h5.trans h4), fun i => (h3 i).imp_right fun h => h.trans h4.symm⟩

/-- **The discs of a block with one component besides the sphere**: the part `b₁ ⊔ c` is the whole building, and the discs are natural. -/
theorem isBlockDiscsFor_of_one {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) {i₀ : α.dom.PieceIdx} (hi : ∀ i, i = i₀ ∨ i = sphereIdx h) {V : Set (Building H 3 (δ.δ 0).δ)} (hV : IsDiscField V (𝒟 (.block, α.cls)).d) (hα : α ∈ V) :
    IsBlockDiscsFor 𝒟 (𝒟 (.block, α.cls)).d h ht := by
  intro i hi' x hx
  obtain rfl := (hi i).resolve_right hi'
  obtain ⟨f, hf⟩ := exists_iso_part (isPart_withSphere h ht i) (withSphere_eq_univ h hi)
  have hc : (comp h ht i).cls = α.cls := (cls_eq_of_iso f).symm
  rw [hc]
  have h1 := hV.natural _ _ f (hV.invariant _ _ ⟨f.symm⟩ hα) x hx
  have h2 : f.φ.φ x = compIncl h ht i x := hf x
  obtain ⟨h', e'⟩ : ∃ h' : CoordAt α.dom (f.φ.φ x), Perturbation.DiscAt.mk h' = (𝒟 (.block, α.cls)).d α (f.φ.φ x) := Quotient.exists_rep _
  have key : ∀ y (_ : f.φ.φ x = y), ∃ k : CoordAt α.dom y, (𝒟 (.block, α.cls)).d α y = Perturbation.DiscAt.mk k ∧ k.1 = h'.1 := by
    rintro _ rfl
    exact ⟨h', e'.symm, rfl⟩
  obtain ⟨k, k1, k2⟩ := key _ h2
  refine ⟨CoordAt.pull f.φ h', k, ?_, k1, Eventually.of_forall fun y => ?_⟩
  · rw [← e'] at h1; exact h1.symm
  · rw [k2]; exact congrArg h'.1 (hf y).symm

/-! ## 2. The conditions -/

/-- **The conditions `BlockInv` for a class with at most two components**: it is sufficient that the data do not perturb on the marked sphere and do not depend on the map on it. -/
theorem blockInv_of_small (hb : b.numParts ≤ 2) (hD : StepData R stdRho 𝒟 ((Position.block, b) : Position × BClass H) (𝒟' (.block, b))) (ho : (sphereClass R).IsOver (R.over (𝒟' (.block, b)).Up) (pullΛ R (𝒟' (.block, b)).Λ))
    (hf : (𝒟' (.block, b)).SphereFree) (hf' : (𝒟' (.block, b)).HasSphereFreeDiscs) : BlockInv R 𝒟' b := by
  have hcl : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ (𝒟' (.block, b)).Up → α.IsMarked ∧ α.cls = b := fun α hα => mem_blockKey_iff.1 ((DataKeys.mem_memSet _ _).1 (hD.sub_class hα))
  have hv : (𝒟' (.block, b)).SphereVanish := fun α hα => ((sphereClass_isOver_iff hD.isOpen_Up).1 ho).2 α hα (hcl α hα).1
  have hol : ∀ α : Building H 3 (δ.δ 0).δ, α.IsMarked → α.data.top = 0 → α.cls = b → α.IsHolomorphic → buildingClass δ α ∈ (𝒟' (.block, b)).U := fun α h _ hα h1 => hD.hol α h1 (mem_blockKey_iff.2 ⟨h, hα⟩)
  have hdiscs : HasBlockDiscs 𝒟' (𝒟' (.block, b)) := by
    obtain ⟨V, v1, v2⟩ := hD.disc (Or.inl rfl)
    have hO := isLevelOpen_buildingClass R hD.isOpen_Up
    refine ⟨V ∩ {α | buildingClass δ α ∈ _}, v1.mono (v1.toIsLevelOpen.inter' hO) inter_subset_left, fun α hα _ => ⟨v2 α hα, ?_⟩, fun α hα h ht _ => ?_⟩
    · obtain ⟨⟨z, t⟩, h1, rfl⟩ := hα
      exact hD.sub h1.1
    · obtain ⟨-, rfl⟩ := hcl α hα.2
      rcases sphereIdx_cases h hb with ⟨-, h1⟩ | ⟨-, i₀, -, h1⟩
      · exact fun i hi => absurd (h1 i) hi
      · exact isBlockDiscsFor_of_one h ht h1 v1 hα.1
  by_cases h1 : b.numParts = 2
  · have h2 : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked), α.cls = b → ∃ i₀, i₀ ≠ sphereIdx h ∧ ∀ i, i = i₀ ∨ i = sphereIdx h := by
      rintro α h rfl
      rcases sphereIdx_cases h hb with ⟨h3, -⟩ | ⟨-, h3⟩
      · omega
      · exact h3
    exact ⟨ho, hf, hf', hasBlockProduct_of_one hD.isOpen_U hD.sub (fun α hα => (hcl α (hD.sub hα)).2) hv h2, hdiscs, hasBlockSols_of_one hD.sub hv h2⟩
  · have h2 : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked), α.cls = b → ∀ i, i = sphereIdx h := by
      rintro α h rfl
      rcases sphereIdx_cases h hb with ⟨-, h3⟩ | ⟨h3, -⟩
      · exact h3
      · exact absurd h3 h1
    exact ⟨ho, hf, hf', hasBlockProduct_of_none hD.isOpen_U hD.sub hD.multi hv fun α h hα => h2 α h (hcl α (hD.sub hα)).2, hdiscs, hasBlockSols_of_none hD.sub hD.multi hv hol h2⟩

/-! ## 3. The step -/

/-- The data of a class with the functors of `sphereClass`. -/
theorem exists_stepData_sphereClass (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hb : ¬ (markedDataKeys δ).IsEmpty ((Position.block, b) : Position × BClass H))
    (hE : EarlierGood R stdRho 𝒟 ((Position.block, b) : Position × BClass H)) (hI : EarlierInv R 𝒟 b) :
    ∃ D : ClassData δ, StepData R stdRho 𝒟 ((Position.block, b) : Position × BClass H) D ∧ (sphereClass R).IsOver (R.over D.Up) (pullΛ R D.Λ) := by
  have hc := moduliCompact hn δ
  have I := stepStatements_marked hn R
  obtain ⟨V₀, Λ, a1, a2, a3, a4, a5, a6, a7⟩ := exists_collar_all_sphere hc I hE fun b' hlt => (hI.sphere hE b' hlt).1
  exact exists_connected_of_class I hn hc hE hb hR (Or.inl rfl) (sphereClass R) (fun h => ⟨h.1, fun x hx => ebClass_of_sphereClass (h.2 x hx)⟩) (hasCutoffs_sphereClass R) (hasFamilies_sphereClass hn hR)
    ⟨V₀, Λ, a1, a2, a3, (sphereClass_isOver_iff a1).2 ⟨a4, fun α hα _ => a7 α hα⟩, a5, a6⟩

/-- **The step, if `Q` is empty**: there are no buildings, and the conditions are empty. -/
theorem blockStep_of_isEmpty (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hb : b.numParts ≤ 2) (hQ : IsEmpty Q) : BlockStep R b := by
  classical
  intro 𝒟 hne hE hI
  have h0 : ∀ α : Building H 3 (δ.δ 0).δ, False := fun α => by
    obtain ⟨x, -, -⟩ := α.isBuilding.nontrivial 0 (Nat.zero_le _)
    exact hQ.elim (α.data.u x)
  have h1 : ∀ z : BldSpace δ, False := fun z => let ⟨α, _⟩ := exists_buildingClass z; h0 α
  obtain ⟨D, hD, ho⟩ := exists_stepData_sphereClass hn hR hne hE hI
  have e : Function.update 𝒟 (.block, b) D (.block, b) = D := Function.update_self _ _ _
  refine ⟨D, hD, blockInv_of_small hb (𝒟 := 𝒟) (by rw [e]; exact hD) (by rw [e]; exact ho) ?_ ?_⟩
  · rw [e]; exact ⟨fun z => (h1 z).elim, fun z => (h1 z).elim, fun z => (h1 (formBase z)).elim, fun z => (h1 z.1).elim⟩
  · rw [e]
    obtain ⟨V, v1, -⟩ := hD.disc (Or.inl rfl)
    exact ⟨V, v1, fun α => (h0 α).elim, fun α => (h0 α).elim⟩

/-- **The step of the recursion for the classes with at most two components.** Two properties of `r_q` are hypotheses here:
* `h₃`: if `Λ` is a multisection over `𝒰` which does not perturb on the marked sphere, then so is `Λ ∘ r_q` over the preimage of `𝒰`;
* `hgp`: if `Λ` is in general position over `𝒰` and `q` is a regular value of the marked sphere on the solutions with one floor, then `Λ ∘ r_q` is in general position at the solutions with one floor. -/
theorem blockStep_of_small (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hb : b.numParts ≤ 2)
    (h₃ : ∀ {𝒰 : Set (BldSpace δ)}, IsOpen 𝒰 → 𝒰 ⊆ markedSet δ → ∀ (q : Q) {Λ : FormSpace δ → ℚ≥0}, (sphereClass R).IsOver (R.over 𝒰) (pullΛ R Λ) → (sphereClass R).IsOver (R.over (viaU q 𝒰)) (pullΛ R (viaSphere q Λ)))
    (hgp : ∀ {𝒰 : Set (BldSpace δ)}, IsOpen 𝒰 → 𝒰 ⊆ markedSet δ → ∀ (q : Q) {Λ : FormSpace δ → ℚ≥0}, (sphereClass R).IsOver (R.over 𝒰) (pullΛ R Λ) → (∀ x, R.g x ∈ 𝒰 → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x) → IsSphereRegular R 𝒰 Λ q →
      ∀ x, R.g x ∈ viaU q 𝒰 → floors δ (R.g x) = 0 → 0 < pullΛ R (viaSphere q Λ) (R.F x) → IsInGeneralPositionAt R.F (pullΛ R (viaSphere q Λ)) x) : BlockStep R b := by
  classical
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact blockStep_of_isEmpty hn hR hb hQ
  intro 𝒟 hne hE hI
  have hc := moduliCompact hn δ
  have hfree : (markedDataKeys δ).free ((Position.block, b) : Position × BClass H) := Or.inl rfl
  obtain ⟨D₀, hD₀, ho⟩ := exists_stepData_sphereClass hn hR hne hE hI
  have hcl : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ D₀.U → Position.Mem .block b α := fun α hα => (DataKeys.mem_memSet _ _).1 (hD₀.sub_class (hD₀.sub hα))
  have hUm : D₀.U ⊆ markedSet δ := fun z hz => by
    obtain ⟨α, rfl⟩ := exists_buildingClass z
    exact mem_markedSet.2 (mem_blockKey_iff.1 (hcl α hz)).1
  have hoU : (sphereClass R).IsOver (R.over D₀.U) (pullΛ R D₀.Λ) := ho.mono (preimage_mono hD₀.sub)
  have heb := ((sphereClass_isOver_iff hD₀.isOpen_U).1 hoU).1
  have hK : IsCompact (ClassData.sols ⟨D₀.U, D₀.U, D₀.Λ, D₀.d⟩) := hD₀.compact
  obtain ⟨q, hq⟩ := exists_isSphereRegular hn hR heb hD₀.generalPos hK
  obtain ⟨V, v1, v2⟩ := hD₀.disc hfree
  have hstep := viaSphereStep hn hc hR hne hE hI continuousOn_setSphereClass isOpen_viaU h₃ (fun p hp t q Λ hs h => isCollar_viaSphere hn hc hE hI hp hs q h)
    fun p hp t q W d' hs hW hpW h => isCoherent_discVia hn hc hE hI hp hs q hW hpW h
  obtain ⟨D, hD, -, -, -, -, h6, h7, h8⟩ := hstep q D₀.U D₀.Λ V D₀.d hD₀.isOpen_U hcl hoU hK
    (fun α ht s => by
      have h1 := Set.ext_iff.1 (hD₀.sols_conn hfree) (buildingClass δ α, s)
      exact (and_iff_left (show 1 ≤ floors δ (buildingClass δ α) by rw [floors_buildingClass]; exact ht)).symm.trans h1)
    hD₀.hol (fun p t hp => ⟨hD₀.collar p t hp, hD₀.coherent hfree p t hp⟩) v1 v2 (hgp hD₀.isOpen_U hUm q hoU hD₀.generalPos hq)
  have e : Function.update 𝒟 (.block, b) D (.block, b) = D := Function.update_self _ _ _
  exact ⟨D, hD, blockInv_of_small hb (𝒟 := 𝒟) (by rw [e]; exact hD) (by rw [e]; exact h8) (by rw [e]; exact h6) (by rw [e]; exact h7)⟩

end SFT
