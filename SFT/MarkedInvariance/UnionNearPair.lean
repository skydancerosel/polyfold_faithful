import SFT.MarkedInvariance.PairMap
import SFT.MarkedInvariance.UnionComponentCuts

/-!
# A union whose parts are near the parts of a given union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3.

* `CutsOnto`: near a union all pairs of solutions near its two parts, with the same value of the common sphere, come from the cut maps.
* **`exists_nhds_pairNum`**: if a solution `z = b' ⊔ c'` with one floor has a component such that `q(z)`, `[b'_j ⊔ c']°`, `[(b' ∖ b'_j) ⊔ c']°` are near `q(α)`, `[b_i ⊔ c]°`, `[(b ∖ b_i) ⊔ c]°` for a solution `α = b ⊔ c`, then `z` is near `[α]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

variable (R 𝒰 Λ) in
/-- **The cut maps are onto near a union**: two solutions near the two parts, with the same value of the common sphere, are the parts of a solution near the union. -/
def CutsOnto (par : orbits H → ZMod 2) : Prop :=
  ∀ (α : Building H 3 (δ.δ 0).δ) (hm : α.IsMarked) (W₁ W₂ : Set α.dom.S) (hW : α.IsSplit hm W₁ W₂), α.data.top = 0 → IsSolutionFor 𝒰 Λ α → α.cls.EndsOK par →
    ∀ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet → R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α → ∀ f : UnionCuts R hW x, ∀ Vx ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x),
      ∃ Y₀ ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 (f.xb 0)), ∃ Y₁ ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 (f.xb 1)), ∀ y₀ ∈ Y₀, ∀ y₁ ∈ Y₁, IsOneSol R 𝒰 Λ y₀ → IsOneSol R 𝒰 Λ y₁ → (∃ q, R.g y₀ ∈ valueSet δ {q} ∧ R.g y₁ ∈ valueSet δ {q}) →
        ∃ y ∈ Vx, IsOneSol R 𝒰 Λ y ∧ R.g (f.cutAt 0 y) = R.g y₀ ∧ R.g (f.cutAt 1 y) = R.g y₁

variable (h : PerturbationOver R 𝒰 Λ) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (hP : UnionPerturbation 𝒰 Λ) {par : orbits H → ZMod 2} (hC : CutsOnto R 𝒰 Λ par) (hn) (hR)

include hs hz hP in
/-- The two parts of a solution for one component are solutions with the same value. -/
theorem parts_solution {β : Building H 3 (δ.δ 0).δ} (hm : β.IsMarked) (ht : β.data.top = 0) (hβ : IsSolutionFor 𝒰 Λ β) (j : β.dom.PieceIdx) (hj : j ≠ sphereIdx hm) :
    IsSolutionFor 𝒰 Λ (comp hm ht j) ∧ IsSolutionFor 𝒰 Λ (rest hm ht j hj) ∧ ∀ q, β.HasMarkValue q → (comp hm ht j).HasMarkValue q ∧ (rest hm ht j hj).HasMarkValue q := by
  have hW := isSplit_comp hm ht j hj
  obtain ⟨h1, h2⟩ := (hP.parts ht hW).1 hβ
  exact ⟨h1, h2, fun q hq => ⟨hasMarkValue_part hW.left hq, hasMarkValue_part hW.right hq⟩⟩

include h hs hz hP hC hn hR in
/-- **A union is near `[α]` if its value and the normal forms of its two parts are near those of `α`.** -/
theorem exists_nhds_pairNum {α : Building H 3 (δ.δ 0).δ} (hok : α.cls.EndsOK par) (q₀ : Q) (hm : α.IsMarked) (ht : α.data.top = 0) (hα : IsSolutionFor 𝒰 Λ α) {q : Q} (hq : α.HasMarkValue q) (i : α.dom.PieceIdx) (hi : i ≠ sphereIdx hm) {Z : Set (BldSpace δ)} (hZ : Z ∈ @nhds (BldSpace δ) _ (buildingClass δ α)) :
    ∃ A ∈ 𝓝 q, ∃ K₀ ∈ @nhds (BldSpace δ) _ (setSphereClass (buildingClass δ (comp hm ht i)) q₀), ∃ K₁ ∈ @nhds (BldSpace δ) _ (setSphereClass (buildingClass δ (rest hm ht i hi)) q₀),
      ∀ β : Building H 3 (δ.δ 0).δ, β.data.top = 0 → IsSolutionFor 𝒰 Λ β → markValue q₀ (buildingClass δ β) ∈ A → pairNum q₀ K₀ K₁ (buildingClass δ β) ≠ 0 → (buildingClass δ β : BldSpace δ) ∈ Z := by
  obtain ⟨x, hx⟩ := h.exists_level_obj hn hR hα
  have hxs := (h.exists_level hR (isTameFredholm_rep hn hR).1 hα hx).choose_spec.2.1
  obtain ⟨f, hf⟩ := exists_componentCuts hxs hx hm ht
  have hg : ContinuousAt (fun y => (R.g y : BldSpace δ)) (R.S.A.X.PObj.levelVal 1 x) := (R.S.γ.continuous.comp continuous_quot_mk).continuousAt
  have hZ' : {y | (R.g y : BldSpace δ) ∈ Z} ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x) := hg.preimage_mem_nhds (by rw [hx]; exact hZ)
  obtain ⟨Y₀, hY₀, Y₁, hY₁, hon⟩ := hC α hm _ _ (isSplit_comp hm ht i hi) ht hα hok x hxs hx (f i hi) _ (inter_mem hZ' hf)
  obtain ⟨s0, s1, sv⟩ := parts_solution hs hz hP hm ht hα i hi
  have n0 := image_g_mem_nhds isOpen_interior (mem_interior_iff_mem_nhds.2 hY₀) (f i hi).left
  have n1 := image_g_mem_nhds isOpen_interior (mem_interior_iff_mem_nhds.2 hY₁) (f i hi).right
  obtain ⟨A, hA, K₀, hK₀, h0⟩ := exists_nhds_fixSet (hs s0.1) (setSphereClass_self (mem_markedSet.1 (hs s0.1)) (hz _ s0) (sv q hq).1) q₀ n0
  obtain ⟨A', hA', K₁, hK₁, h1⟩ := exists_nhds_fixSet (hs s1.1) (setSphereClass_self (mem_markedSet.1 (hs s1.1)) (hz _ s1) (sv q hq).2) q₀ n1
  refine ⟨A ∩ A', inter_mem hA hA', K₀, hK₀, K₁, hK₁, fun β htβ hβ hA'' hK => ?_⟩
  have hmβ := mem_markedSet.1 (hs hβ.1)
  obtain ⟨q', hq'⟩ := exists_markValue hs hz hβ
  have e1 : markValue q₀ (buildingClass δ β) = q' := markValue_eq q₀ (hs hβ.1) (setSphereClass_self hmβ (hz β hβ) hq')
  rw [e1] at hA''
  obtain ⟨p, hp, hpK⟩ := (@Multiset.countP_pos _ _ (fun _ => Classical.propDecidable _) _).1 (Nat.pos_of_ne_zero hK)
  replace hp : p ∈ β.partPairs := (congrArg (p ∈ ·) (classPairs_buildingClass β)).mp hp
  obtain ⟨j, hj, hpj⟩ := (mem_partPairs_iff hmβ htβ).1 hp
  obtain ⟨t0, t1, tv⟩ := parts_solution hs hz hP hmβ htβ hβ j hj
  have m0 : p.1 ∈ R.g '' interior Y₀ := h0 _ (by rw [hpj]; exact (mem_fixSet_iff (mem_markedSet.1 (hs t0.1)) (hz _ t0) (tv q' hq').1).2 hA''.1) hpK.1
  have m1 : p.2 ∈ R.g '' interior Y₁ := h1 _ (by rw [hpj]; exact (mem_fixSet_iff (mem_markedSet.1 (hs t1.1)) (hz _ t1) (tv q' hq').2).2 hA''.2) hpK.2
  obtain ⟨y₀, hy₀, e₀⟩ := m0
  obtain ⟨y₁, hy₁, e₁⟩ := m1
  have p0 : p.1 = buildingClass δ (comp hmβ htβ j) := congrArg Prod.fst hpj
  have p1 : p.2 = buildingClass δ (rest hmβ htβ j hj) := congrArg Prod.snd hpj
  obtain ⟨y, ⟨hyZ, hyf⟩, ⟨γ, g1, g2, g3⟩, c0, c1⟩ := hon y₀ (interior_subset hy₀) y₁ (interior_subset hy₁) ⟨_, e₀.trans p0, Nat.sub_self _, t0⟩ ⟨_, e₁.trans p1, Nat.sub_self _, t1⟩
    ⟨q', by rw [e₀.trans p0]; exact (mem_valueSet_iff' (mem_markedSet.1 (hs t0.1)) (tv q' hq').1).2 rfl, by rw [e₁.trans p1]; exact (mem_valueSet_iff' (mem_markedSet.1 (hs t1.1)) (tv q' hq').2).2 rfl⟩
  have hp' : p ∈ γ.partPairs := (congrArg (p ∈ ·) (hyf γ g1)).mpr (Multiset.mem_map.2 ⟨⟨i, (mem_nonSpheres_iff hm).2 hi⟩, Finset.mem_attach _ _, Prod.ext (c0.trans e₀) (c1.trans e₁)⟩)
  have e2 := buildingClass_eq_of_mem_partPairs (mem_markedSet.1 (hs g3.1)) g2 hmβ htβ (hz γ g3) (hz β hβ) hp' hp
  rw [← e2, ← g1]; exact hyZ

end SFT
