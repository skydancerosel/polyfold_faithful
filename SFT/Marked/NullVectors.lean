import SFT.Marked.EvaluationForms

/-!
Eliashberg–Givental–Hofer, *Introduction to symplectic field theory* (GAFA 2000, Special volume), 1.7 and 2.3.

# Variations along which the values at the marked points are constant

On a face of buildings with three or more pieces there is a variation which moves the pieces against each other and does not change a
single piece. To first order the values at the marked points do not change along it. So `Ω_w` vanishes there in the top degree.

* `IsNullVec P Q m x α`: the derivatives of the finitely many values `m` vanish at the tangent vector `α`; it does not depend on the
  numbering (`IsNullVec.of_numbering`).
* **`isNullVec_of_parts`**: let `m(f(z)) = ∑_b m(f_b(z))` (the values of a building are those of its parts) and `Tf_b(v) = 0` for all
  parts `b`. Then `Tf(v)` is a null vector of `m`.
* **`wordForm_eq_zero_of_isNullVec`**: `Ω_w` vanishes on a subspace of dimension `≤ deg w` which contains a null vector `≠ 0`;
  `evalForm_eq_zero_of_parts`: this for the values at the marked points of the buildings.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Polyfold Polyfold.MPolyfold
open scoped Manifold ContDiff

noncomputable section

namespace SFT

variable {X Z N : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {PZ : MPolyfold Z}
  [TopologicalSpace N] [T2Space N] [ParacompactSpace N] {Q : MPolyfold N} {m m₁ m₂ : X → Multiset N}

/-- Two numberings differ by a permutation, to first order at each point. -/
theorem Numbering.exists_equiv {x₀ x₁ : X} (T : Numbering P Q m x₀) (T' : Numbering P Q m x₁) (x : P.Level 1) (hx : P.levelVal 1 x ∈ T.U) (hx' : P.levelVal 1 x ∈ T'.U) :
    ∃ τ : Fin T.n ≃ Fin T'.n, (∀ j, T.e j (P.levelVal 1 x) = T'.e (τ j) (P.levelVal 1 x)) ∧ ∀ j, ∀ α ∈ P.tangentFiber x, tangentMapOn (T.smooth j) α = tangentMapOn (T'.smooth (τ j)) α := by
  obtain ⟨U, hU, h0, n, e, he, hv⟩ := T
  obtain ⟨U', hU', h0', n', e', he', hv'⟩ := T'
  obtain rfl : n = n' := by
    have h := congrArg Multiset.card ((hv _ hx).symm.trans (hv' _ hx'))
    simpa using h
  have hW := hU.inter hU'
  obtain ⟨τ, h1, h2⟩ := exists_perm_tangentMapOn (fun j => (he j).mono hW inter_subset_left) (fun j => (he' j).mono hW inter_subset_right)
    (fun y hy => exists_perm_of_map_eq ((hv y hy.1).symm.trans (hv' y hy.2))) (x := x) ⟨hx, hx'⟩ hW
  refine ⟨τ, h1, fun j α hα => ?_⟩
  have hα' : α ∈ P.tangentPreimage (U ∩ U') := by
    rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber hα]; exact ⟨hx, hx'⟩
  exact (tangentMapOn_mono (he j) hW inter_subset_left hα').symm.trans ((h2 j α hα).trans (tangentMapOn_mono (he' (τ j)) hW inter_subset_right hα'))

theorem eq_zero_of_coe_eq {y y' : Q.Level 1} (h : y = y') {β : Q.tangentFiber y} {β' : Q.tangentFiber y'} (hβ : β.1 = β'.1) (h0 : β = 0) : β' = 0 := by
  subst h; exact (Subtype.ext hβ).symm.trans h0

/-- **A null vector of the values `m`**: the derivatives of all values vanish at `α`. -/
def IsNullVec (P : MPolyfold X) (Q : MPolyfold N) (m : X → Multiset N) (x : P.Level 1) (α : P.tangentFiber x) : Prop :=
  ∀ (x₀ : X) (T : Numbering P Q m x₀) (hx : P.levelVal 1 x ∈ T.U) (j : Fin T.n) (y : Q.Level 1) (hy : T.e j (P.levelVal 1 x) = Q.levelVal 1 y), tangentMapOnCLM (T.smooth j) hx hy α = 0

/-- One numbering is enough. -/
theorem IsNullVec.of_numbering {x : P.Level 1} {α : P.tangentFiber x} {x₀ : X} (T : Numbering P Q m x₀) (hx : P.levelVal 1 x ∈ T.U)
    (h : ∀ j, ∃ (y : Q.Level 1) (hy : T.e j (P.levelVal 1 x) = Q.levelVal 1 y), tangentMapOnCLM (T.smooth j) hx hy α = 0) : IsNullVec P Q m x α := fun x₁ T' hx' j y hy => by
  obtain ⟨τ, h1, h2⟩ := T.exists_equiv T' x hx hx'
  obtain ⟨i, rfl⟩ := τ.surjective j
  obtain ⟨y', hy', h3⟩ := h i
  refine eq_zero_of_coe_eq (level_ext (hy'.symm.trans ((h1 i).trans hy))) ?_ h3
  rw [tangentMapOnCLM_apply, tangentMapOnCLM_apply]
  exact h2 i α.1 α.2

theorem IsNullVec.zero {x : P.Level 1} {α : P.tangentFiber x} : IsNullVec P Q (fun _ => 0) x α := fun x₀ T hx j => by
  have h := congrArg Multiset.card (T.values _ hx)
  rw [Multiset.card_zero, Multiset.card_map] at h
  have h1 : T.n = 0 := (Finset.card_fin T.n).symm.trans h.symm
  exact (h1 ▸ j : Fin 0).elim0

theorem IsNullVec.add (hm₁ : IsFiniteValued P Q m₁) (hm₂ : IsFiniteValued P Q m₂) {x : P.Level 1} {α : P.tangentFiber x} (h₁ : IsNullVec P Q m₁ x α) (h₂ : IsNullVec P Q m₂ x α) :
    IsNullVec P Q (fun y => m₁ y + m₂ y) x α := by
  obtain ⟨T₁⟩ := hm₁ (P.levelVal 1 x)
  obtain ⟨T₂⟩ := hm₂ (P.levelVal 1 x)
  have hα : α.1 ∈ P.tangentPreimage (T₁.U ∩ T₂.U) := by
    rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber α.2]; exact ⟨T₁.mem, T₂.mem⟩
  refine IsNullVec.of_numbering (T₁.add T₂) (T₁.add T₂).mem fun j => ⟨Q.levelMk 1 _ (((T₁.add T₂).smooth j).mapsTo_levelSet 1 ⟨(T₁.add T₂).mem, levelVal_mem x⟩), (levelVal_levelMk _ _ _).symm, ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · have e1 : ∀ y, T₁.e j y = (T₁.add T₂).e (Fin.castAdd _ j) y := fun y => (congrFun (Fin.append_left T₁.e T₂.e j) y).symm
    refine eq_zero_of_coe_eq (β := tangentMapOnCLM (T₁.smooth j) T₁.mem (levelVal_levelMk 1 _ ((T₁.smooth j).mapsTo_levelSet 1 ⟨T₁.mem, levelVal_mem x⟩)).symm α)
      (level_ext (by rw [levelVal_levelMk, levelVal_levelMk]; exact e1 _)) ?_ (h₁ _ T₁ T₁.mem j _ _)
    rw [tangentMapOnCLM_apply, tangentMapOnCLM_apply]
    exact tangentMapOn_congr _ _ (T₁.isOpen.inter T₂.isOpen) inter_subset_left subset_rfl (fun y _ => e1 y) hα
  · have e1 : ∀ y, T₂.e j y = (T₁.add T₂).e (Fin.natAdd _ j) y := fun y => (congrFun (Fin.append_right T₁.e T₂.e j) y).symm
    refine eq_zero_of_coe_eq (β := tangentMapOnCLM (T₂.smooth j) T₂.mem (levelVal_levelMk 1 _ ((T₂.smooth j).mapsTo_levelSet 1 ⟨T₂.mem, levelVal_mem x⟩)).symm α)
      (level_ext (by rw [levelVal_levelMk, levelVal_levelMk]; exact e1 _)) ?_ (h₂ _ T₂ T₂.mem j _ _)
    rw [tangentMapOnCLM_apply, tangentMapOnCLM_apply]
    exact tangentMapOn_congr _ _ (T₁.isOpen.inter T₂.isOpen) inter_subset_right subset_rfl (fun y _ => e1 y) hα

theorem isFiniteValued_zero : IsFiniteValued P Q fun _ => 0 := fun x =>
  ⟨⟨univ, isOpen_univ, mem_univ x, 0, fun j => j.elim0, fun j => j.elim0, fun _ _ => rfl⟩⟩

/-- `Tf(v)` is a null vector of `m` if and only if `v` is one of `m ∘ f`. -/
theorem isNullVec_comp_iff (hm : IsFiniteValued P Q m) {f : Z → X} (hf : PZ.IsScSmoothMap P f) {z : PZ.Level 1} (v : PZ.tangentFiber z) :
    IsNullVec PZ Q (m ∘ f) z v ↔ IsNullVec P Q m (liftLevelOneMap hf z) (tangentFiberMap hf z v) := by
  obtain ⟨T⟩ := hm (f (PZ.levelVal 1 z))
  have hv : v.1 ∈ PZ.tangentPreimage (f ⁻¹' T.U) := by
    rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber v.2]; exact T.mem
  have hf' : PZ.IsScSmoothOn P f (f ⁻¹' T.U) := IsScSmoothOn.mono hf (T.comp hf).isOpen (subset_univ _)
  have key : ∀ (j : Fin T.n) (y : Q.Level 1) (hy : T.e j (f (PZ.levelVal 1 z)) = Q.levelVal 1 y),
      tangentMapOnCLM ((T.comp hf).smooth j) T.mem hy v = tangentMapOnCLM (x := liftLevelOneMap hf z) (T.smooth j) T.mem hy (tangentFiberMap hf z v) := fun j y hy => Subtype.ext (by
    refine Eq.trans ?_ (tangentMapOnCLM_apply (T.smooth j) (x := liftLevelOneMap hf z) T.mem hy _).symm
    refine (tangentMapOnCLM_apply ((T.comp hf).smooth j) T.mem hy v).trans ((tangentMapOn_comp (T.smooth j) hf' (fun _ h => h) hv).trans ?_)
    exact congrArg (tangentMapOn (T.smooth j)) ((tangentMapOn_eq_tangentMap hf hf' hv).trans (coe_tangentFiberMap_apply hf v).symm))
  have hy : ∀ j, T.e j (f (PZ.levelVal 1 z)) = Q.levelVal 1 (Q.levelMk 1 _ ((T.smooth j).mapsTo_levelSet 1 ⟨T.mem, levelVal_mem (liftLevelOneMap hf z)⟩)) := fun j => (levelVal_levelMk _ _ _).symm
  exact ⟨fun h => IsNullVec.of_numbering T T.mem fun j => ⟨_, hy j, (key j _ (hy j)).symm.trans (h _ (T.comp hf) T.mem j _ (hy j))⟩,
    fun h => IsNullVec.of_numbering (T.comp hf) T.mem fun j => ⟨_, hy j, (key j _ (hy j)).trans (h _ T T.mem j _ (hy j))⟩⟩

theorem isNullVec_zero_vec (x : P.Level 1) : IsNullVec P Q m x 0 := fun _ T hx j _ hy => map_zero (tangentMapOnCLM (T.smooth j) hx hy)

/-- **Variations which are constant on the parts.** Let the values at `f(z)` be those at the parts `f_b(z)`, and let the variation `v` be
constant on each part, `Tf_b(v) = 0`. Then the derivatives of the values vanish at `Tf(v)`. -/
theorem isNullVec_of_parts (hm : IsFiniteValued P Q m) {B : Type*} [Fintype B] {f : Z → X} (hf : PZ.IsScSmoothMap P f) {fb : B → Z → X} (hfb : ∀ b, PZ.IsScSmoothMap P (fb b))
    (hsum : ∀ z, m (f z) = ∑ b, m (fb b z)) {z : PZ.Level 1} {v : PZ.tangentFiber z} (hv : ∀ b, tangentFiberMap (hfb b) z v = 0) :
    IsNullVec P Q m (liftLevelOneMap hf z) (tangentFiberMap hf z v) := by
  classical
  refine (isNullVec_comp_iff hm hf v).1 ?_
  have h : ∀ s : Finset B, IsFiniteValued PZ Q (fun z => ∑ b ∈ s, m (fb b z)) ∧ IsNullVec PZ Q (fun z => ∑ b ∈ s, m (fb b z)) z v := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨isFiniteValued_zero, IsNullVec.zero⟩
    | cons b s hb ih =>
      have h1 : IsNullVec PZ Q (m ∘ fb b) z v := (isNullVec_comp_iff hm (hfb b) v).2 (by rw [hv b]; exact isNullVec_zero_vec _)
      simp only [Finset.sum_cons]
      exact ⟨(hm.comp (hfb b)).add ih.1, h1.add (hm.comp (hfb b)) ih.1 ih.2⟩
  have h2 : m ∘ f = fun z => ∑ b, m (fb b z) := funext hsum
  rw [h2]
  exact (h Finset.univ).2

/-- **`Ω_w = 0` in the top degree if there is a null vector.** -/
theorem wordForm_eq_zero_of_isNullVec {ι : Type*} {d : ι → ℕ} (hm : IsFiniteValued P Q m) (Θ : ∀ i, FormFam Q (d i)) (w : List ι) {x : P.Level 1} (V : Submodule ℝ (P.tangentFiber x)) [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ V ≤ wordDeg d w) {v : P.tangentFiber x} (hvV : v ∈ V) (hv0 : v ≠ 0) (hv : IsNullVec P Q m x v)
    (α : Fin (wordDeg d w) → P.tangentFiber x) (hα : ∀ i, α i ∈ V) : wordForm hm Θ w x α = 0 := by
  obtain ⟨T⟩ := hm (P.levelVal 1 x)
  exact wordForm_eq_zero_of_null hm Θ w T x T.mem V hV hvV hv0 (fun j y hy => hv _ T T.mem j y hy) α hα

/-! ## The buildings -/

section Rep

open GWMemoir GWMemoir.General Polyfold.CylinderSobolev Polyfold.GroupoidalCategory EpGroupoid StrongPolyfoldBundle SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}
  [CompactSpace Q] [HasProperEmbedding E Q] (R : CRRep δ)

/-- **`Ω_w` vanishes in the top degree at a building with a variation `v` which is constant on the parts.** Here `f` is a family of
buildings, `f_b` the families of the parts, which together have the marked points of `f`, and `V` is a tangent space of dimension
`≤ deg w` which contains `Tf(v) ≠ 0`. -/
theorem evalForm_eq_zero_of_parts {B : Type*} [Fintype B] {f : Z → R.S.A.Obj} (hf : PZ.IsScSmoothMap R.S.A.X.PObj f) {fb : B → Z → R.S.A.Obj} (hfb : ∀ b, PZ.IsScSmoothMap R.S.A.X.PObj (fb b))
    (hsum : ∀ z, markValues R (f z) = ∑ b, markValues R (fb b z)) {z : PZ.Level 1} {v : PZ.tangentFiber z} (hv : ∀ b, tangentFiberMap (hfb b) z v = 0) (hv0 : tangentFiberMap hf z v ≠ 0)
    {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (w : List ι) (V : Submodule ℝ (R.S.A.X.PObj.tangentFiber (liftLevelOneMap hf z))) [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ V ≤ wordDeg d w) (hvV : tangentFiberMap hf z v ∈ V) (α : Fin (wordDeg d w) → R.S.A.X.PObj.tangentFiber (liftLevelOneMap hf z)) (hα : ∀ i, α i ∈ V) :
    evalForm R Θ w (liftLevelOneMap hf z) α = 0 :=
  wordForm_eq_zero_of_isNullVec (isFiniteValued_markValues R) _ w V hV hvV hv0 (isNullVec_of_parts (isFiniteValued_markValues R) hf hfb hsum hv) α hα

end Rep

end SFT
