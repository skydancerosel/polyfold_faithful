import SFT.Perturbation.EndBlindCutoffTransport
import Polyfold.Chapter15.RestrictedClassCollar

/-!
# Cut-off functions which do not see the ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.1; HWZ, *Polyfold and Fredholm Theory*, §5.5, §15.3.

The class `ebClass a` of the end-blind multisections has cut-off functions along compact sets.  The functions of the class are not small in the topology of the objects off a neighbourhood of a point, since they do not see the maps near the
free punctures.  Along a compact set `C` this is not needed: the sets `{f_{i₁} ≤ ε, …, f_{i_k} ≤ ε} ∩ C` for the functions of `exists_fns` are arbitrarily small.  The cut-off functions are defined on a neighbourhood of `C` only.

* `Perturbation.IsSmoothClass`: classes of germs of functions, closed under sums, products and compositions with smooth functions of one variable.
* **`Perturbation.exists_bump_of_isCompact`**, **`Perturbation.exists_cutoff_of_separating`**: the argument, on a regular space.
* **`exists_cutoff_ebClass`**, **`hasCutoffs_ebClass`**: `(ebClass a).HasCutoffs`; the functions have in addition the local form `HasCoreRep`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SFT

/-! ## 1. The argument on a topological space -/

namespace Perturbation

variable {Z : Type*} [TopologicalSpace Z]

/-- **A class of germs of functions** `P f z`, closed under sums, products and smooth functions of one variable. -/
structure IsSmoothClass (P : (Z → ℝ) → Z → Prop) : Prop where
  const : ∀ c z, P (fun _ => c) z
  add : ∀ {f g z}, P f z → P g z → P (fun y => f y + g y) z
  mul : ∀ {f g z}, P f z → P g z → P (fun y => f y * g y) z
  comp : ∀ {f z} {σ : ℝ → ℝ}, ContDiff ℝ ∞ σ → P f z → P (fun y => σ (f y)) z
  congr : ∀ {f g z}, P f z → (∀ᶠ y in 𝓝 z, g y = f y) → P g z

theorem IsSmoothClass.sum {P : (Z → ℝ) → Z → Prop} (h : IsSmoothClass P) {ι : Type*} (s : Finset ι) {f : ι → Z → ℝ} {z : Z} (hf : ∀ i ∈ s, P (f i) z) : P (fun y => ∑ i ∈ s, f i y) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.const 0 z
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact h.add (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **Functions which separate `x`** from the other points of a neighbourhood `U`: they are `≥ 0`, vanish at `x`, belong to the class on `U`, and `x` is their only common zero in `U`. -/
def Separates (P : (Z → ℝ) → Z → Prop) (x : Z) : Prop := ∃ (U : Set Z) (ι : Type) (f : ι → Z → ℝ), IsOpen U ∧ x ∈ U ∧ (∀ i y, 0 ≤ f i y) ∧ (∀ i, f i x = 0) ∧ (∀ i, ContinuousOn (f i) U) ∧ (∀ i, ∀ y ∈ U, P (f i) y) ∧
  ∀ y ∈ U, (∀ i, f i y = 0) → y = x

variable [T2Space Z] [RegularSpace Z] {P : (Z → ℝ) → Z → Prop} (hP : IsSmoothClass P)

include hP in
/-- **Bump functions along a compact set**: for `x ∈ B`, `B` open, there is a function of the class on a neighbourhood `V` of `C` with values in `[0, 1]`, equal to `1` near `x` and to `0` on `V ∖ B`. -/
theorem exists_bump_of_isCompact {C : Set Z} (hC : IsCompact C) {x : Z} (hx : Separates P x) {B : Set Z} (hB : IsOpen B) (hxB : x ∈ B) :
    ∃ (V O : Set Z) (β : Z → ℝ), IsOpen V ∧ C ⊆ V ∧ (∀ y ∈ V, P β y) ∧ (∀ y, β y ∈ Icc (0 : ℝ) 1) ∧ IsOpen O ∧ x ∈ O ∧ (∀ y ∈ O, β y = 1) ∧ ∀ y ∈ V, y ∉ B → β y = 0 := by
  classical
  obtain ⟨U, ι, f, hU, hxU, f0, fx, fc, fP, fs⟩ := hx
  obtain ⟨T, hT, hTc, hTU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
  set U' := interior T with hU'
  have hxU' : x ∈ U' := mem_interior_iff_mem_nhds.2 hT
  have hclU : closure U' ⊆ U := (closure_minimal interior_subset hTc).trans hTU
  set B' := B ∩ U' with hB'
  have hB'o : IsOpen B' := hB.inter isOpen_interior
  -- finitely many functions are enough
  have hK : IsCompact (C ∩ (closure U' \ B')) := hC.inter_right (isClosed_closure.sdiff hB'o)
  obtain ⟨s, hs⟩ : ∃ s : Finset ι, ∀ y ∈ C ∩ (closure U' \ B'), 0 < ∑ i ∈ s, f i y := by
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun i => U ∩ f i ⁻¹' Ioi 0) (fun i => (fc i).isOpen_inter_preimage hU isOpen_Ioi) fun y hy => by
      by_contra hcon
      refine hy.2.2 ?_
      rw [fs y (hclU hy.2.1) fun i => ?_]
      · exact ⟨hxB, hxU'⟩
      · exact le_antisymm (not_lt.1 fun h => hcon (mem_iUnion.2 ⟨i, hclU hy.2.1, h⟩)) (f0 i y)
    refine ⟨s, fun y hy => ?_⟩
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (hs hy)
    exact Finset.sum_pos' (fun j _ => f0 j y) ⟨i, hi, h.2⟩
  set g : Z → ℝ := fun y => ∑ i ∈ s, f i y with hg
  have gc : ContinuousOn g U := continuousOn_finsetSum s fun i _ => fc i
  obtain ⟨ε, hε, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ C ∩ (closure U' \ B'), ε < g y := by
    rcases (C ∩ (closure U' \ B')).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => absurd (he ▸ hy) (notMem_empty y)⟩
    · obtain ⟨y₀, h0, h1⟩ := hK.exists_isMinOn hne (gc.mono fun y hy => hclU hy.2.1)
      exact ⟨g y₀ / 2, half_pos (hs y₀ h0), fun y hy => (half_lt_self (hs y₀ h0)).trans_le (h1 hy)⟩
  set σ : ℝ → ℝ := fun t => Real.smoothTransition (2 - 2 * t / ε) with hσ
  have hσc : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const ε))
  have hσ0 : ∀ t, ε ≤ t → σ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    have : 1 ≤ t / ε := (one_le_div hε).2 ht
    have e : 2 * t / ε = 2 * (t / ε) := by ring
    rw [e]; linarith)
  have hσ1 : ∀ t, t ≤ ε / 2 → σ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    have : t / ε ≤ 1 / 2 := by rw [div_le_iff₀ hε]; linarith
    have e : 2 * t / ε = 2 * (t / ε) := by ring
    rw [e]; linarith)
  have hTcl : IsClosed (closure U' ∩ g ⁻¹' Iic ε) := (gc.mono hclU).preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  refine ⟨((closure U' ∩ g ⁻¹' Iic ε) \ B')ᶜ, U ∩ g ⁻¹' Iio (ε / 2) ∩ U', fun y => if y ∈ U' then σ (g y) else 0, (hTcl.sdiff hB'o).isOpen_compl, fun y hy h => ?_, fun y hy => ?_, fun y => ?_,
    (gc.isOpen_inter_preimage hU isOpen_Iio).inter isOpen_interior, ⟨⟨hxU, ?_⟩, hxU'⟩, fun y hy => ?_, fun y hy hyB => ?_⟩
  · exact absurd h.1.2 (not_le.2 (hεK y ⟨hy, h.1.1, h.2⟩))
  · by_cases h1 : y ∈ U'
    · refine hP.congr (hP.comp hσc (hP.sum s fun i _ => fP i y (hclU (subset_closure h1)))) ?_
      filter_upwards [isOpen_interior.mem_nhds h1] with z hz using if_pos hz
    · refine hP.congr (hP.const 0 y) ?_
      by_cases h2 : y ∈ closure U'
      · have h3 : ε < g y := not_le.1 fun h => hy ⟨⟨h2, h⟩, fun h => h1 h.2⟩
        filter_upwards [(gc.isOpen_inter_preimage hU isOpen_Ioi).mem_nhds ⟨hclU h2, h3⟩] with z hz
        split_ifs
        · exact hσ0 _ hz.2.le
        · rfl
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h2] with z hz using if_neg fun h => hz (subset_closure h)
  · dsimp only
    split_ifs
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · have : g x = 0 := Finset.sum_eq_zero fun i _ => fx i
    rw [mem_preimage, this]; exact half_pos hε
  · exact (if_pos hy.2).trans (hσ1 _ (le_of_lt hy.1.2))
  · dsimp only
    split_ifs with h1
    · exact hσ0 _ (not_le.1 fun h => hy ⟨⟨subset_closure h1, h⟩, fun h => hyB h.1⟩).le
    · rfl

omit [T2Space Z] [RegularSpace Z] in
include hP in
/-- The quotient of the sums of finitely many bump functions. -/
theorem exists_cutoff_of_bumps {C D₀ D₁ : Set Z} {ι : Type*} (t : Finset ι) {V O B : ι → Set Z} {β : ι → Z → ℝ} (J : ι → Prop) (hV : ∀ i, IsOpen (V i)) (hCV : ∀ i, C ⊆ V i) (hβ : ∀ i, ∀ y ∈ V i, P (β i) y)
    (h01 : ∀ i y, β i y ∈ Icc (0 : ℝ) 1) (hO : ∀ i, IsOpen (O i)) (h1 : ∀ i, ∀ y ∈ O i, β i y = 1) (h0 : ∀ i, ∀ y ∈ V i, y ∉ B i → β i y = 0) (ht : C ⊆ ⋃ i ∈ t, O i)
    (hB₀ : ∀ i, J i → Disjoint (closure (B i)) D₀) (hB₁ : ∀ i, ¬ J i → Disjoint (closure (B i)) D₁) :
    ∃ (V : Set Z) (χ : Z → ℝ), IsOpen V ∧ C ⊆ V ∧ (∀ y ∈ V, P χ y) ∧ (∀ y ∈ V, χ y ∈ Icc (0 : ℝ) 1) ∧ (∃ O, IsOpen O ∧ D₀ ⊆ O ∧ ∀ y ∈ O ∩ V, χ y = 0) ∧ ∃ O, IsOpen O ∧ D₁ ⊆ O ∧ ∀ y ∈ O ∩ V, χ y = 1 := by
  classical
  obtain ⟨ρ, hρ, hρ'⟩ := Polyfold.LocalPart.exists_contDiff_inv one_pos
  obtain ⟨S, hS⟩ : ∃ S : Z → ℝ, S = fun y => ∑ i ∈ t, β i y := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S : Z → ℝ, S = fun y => ∑ i ∈ t.filter J, β i y := ⟨_, rfl⟩
  have hS₁0 : ∀ y, 0 ≤ S₁ y := fun y => by rw [hS₁]; exact Finset.sum_nonneg fun x _ => (h01 x y).1
  have hSS : ∀ y, S₁ y ≤ S y := fun y => by rw [hS, hS₁]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => (h01 x y).1
  have hSone : ∀ y ∈ ⋃ i ∈ t, O i, 1 ≤ S y := fun y hy => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    rw [← h1 x y hy, hS]
    exact Finset.single_le_sum (f := fun x => β x y) (fun x _ => (h01 x y).1) hx
  have hval : ∀ y ∈ ⋃ i ∈ t, O i, S₁ y * ρ (S y) = S₁ y / S y := fun y hy => by rw [hρ' _ (hSone y hy), div_eq_mul_inv]
  have hP₁ : ∀ y ∈ ⋂ i ∈ t, V i, P S₁ y ∧ P S y := fun y hy => by
    have hV : ∀ x ∈ t, y ∈ V x := fun x hx => mem_iInter₂.1 hy x hx
    rw [hS, hS₁]
    exact ⟨hP.sum _ fun x hx => hβ x y (hV x (Finset.mem_filter.1 hx).1), hP.sum _ fun x hx => hβ x y (hV x hx)⟩
  have hO₀ : ∀ y ∈ ⋂ i ∈ t.filter J, (closure (B i))ᶜ, y ∈ ⋂ i ∈ t, V i → S₁ y = 0 := fun y hy hyV => by
    rw [hS₁]
    exact Finset.sum_eq_zero fun x hx => h0 x y (mem_iInter₂.1 hyV x (Finset.mem_filter.1 hx).1) fun h => mem_iInter₂.1 hy x hx (subset_closure h)
  have hO₁ : ∀ y ∈ ⋂ i ∈ t.filter fun i => ¬ J i, (closure (B i))ᶜ, y ∈ ⋂ i ∈ t, V i → S₁ y = S y := fun y hy hyV => by
    rw [hS, hS₁]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx' => ?_
    have hx'' : x ∈ t.filter fun i => ¬ J i := Finset.mem_filter.2 ⟨hx, fun h => hx' (Finset.mem_filter.2 ⟨hx, h⟩)⟩
    exact h0 x y (mem_iInter₂.1 hyV x hx) fun h => mem_iInter₂.1 hy x hx'' (subset_closure h)
  refine ⟨(⋂ i ∈ t, V i) ∩ ⋃ i ∈ t, O i, fun y => S₁ y * ρ (S y), (isOpen_biInter_finset fun x _ => hV x).inter (isOpen_biUnion fun x _ => hO x), subset_inter (subset_iInter₂ fun x _ => hCV x) ht,
    fun y hy => hP.mul (hP₁ y hy.1).1 (hP.comp hρ (hP₁ y hy.1).2), fun y hy => ?_,
    ⟨⋂ i ∈ t.filter J, (closure (B i))ᶜ, isOpen_biInter_finset fun x _ => isClosed_closure.isOpen_compl, subset_iInter₂ fun x hx y hy h => disjoint_left.1 (hB₀ x (Finset.mem_filter.1 hx).2) h hy, fun y hy => ?_⟩,
    ⟨⋂ i ∈ t.filter fun i => ¬ J i, (closure (B i))ᶜ, isOpen_biInter_finset fun x _ => isClosed_closure.isOpen_compl, subset_iInter₂ fun x hx y hy h => disjoint_left.1 (hB₁ x (Finset.mem_filter.1 hx).2) h hy, fun y hy => ?_⟩⟩
  · have h3 := hSone y hy.2
    change S₁ y * ρ (S y) ∈ _
    rw [hval y hy.2]
    exact ⟨div_nonneg (hS₁0 y) (by linarith), (div_le_one (by linarith)).2 (hSS y)⟩
  · change S₁ y * ρ (S y) = 0
    rw [hO₀ y hy.1 hy.2.1, zero_mul]
  · have h3 := hSone y hy.2.2
    change S₁ y * ρ (S y) = 1
    rw [hval y hy.2.2, hO₁ y hy.1 hy.2.1, div_self (by linarith)]

include hP in
/-- **Cut-off functions along a compact set**: for closed disjoint `D₀`, `D₁` there is a function `χ` of the class on a neighbourhood `V` of `C` with values in `[0, 1]`, `χ = 0` near `D₀` and `χ = 1` near `D₁` in `V`. -/
theorem exists_cutoff_of_separating {C D₀ D₁ : Set Z} (hC : IsCompact C) (h : ∀ x ∈ C, Separates P x) (hD₀ : IsClosed D₀) (hD₁ : IsClosed D₁) (hD : Disjoint D₀ D₁) :
    ∃ (V : Set Z) (χ : Z → ℝ), IsOpen V ∧ C ⊆ V ∧ (∀ y ∈ V, P χ y) ∧ (∀ y ∈ V, χ y ∈ Icc (0 : ℝ) 1) ∧ (∃ O, IsOpen O ∧ D₀ ⊆ O ∧ ∀ y ∈ O ∩ V, χ y = 0) ∧ ∃ O, IsOpen O ∧ D₁ ⊆ O ∧ ∀ y ∈ O ∩ V, χ y = 1 := by
  have h1 : ∀ x : C, ∃ B : Set Z, IsOpen B ∧ x.1 ∈ B ∧ (x.1 ∈ D₁ → Disjoint (closure B) D₀) ∧ (x.1 ∉ D₁ → Disjoint (closure B) D₁) := fun x => by
    have key : ∀ D : Set Z, IsClosed D → x.1 ∉ D → ∃ B : Set Z, IsOpen B ∧ x.1 ∈ B ∧ Disjoint (closure B) D := fun D hDc hx => by
      obtain ⟨T, hT, hTc, hTD⟩ := exists_mem_nhds_isClosed_subset (hDc.isOpen_compl.mem_nhds hx)
      exact ⟨interior T, isOpen_interior, mem_interior_iff_mem_nhds.2 hT, disjoint_left.2 fun y hy => hTD (closure_minimal interior_subset hTc hy)⟩
    by_cases hx : x.1 ∈ D₁
    · obtain ⟨B, b1, b2, b3⟩ := key D₀ hD₀ fun h' => disjoint_left.1 hD h' hx
      exact ⟨B, b1, b2, fun _ => b3, fun h => absurd hx h⟩
    · obtain ⟨B, b1, b2, b3⟩ := key D₁ hD₁ hx
      exact ⟨B, b1, b2, fun h => absurd h hx, fun _ => b3⟩
  choose B hB hxB hB₀ hB₁ using h1
  choose V O β v1 v2 v3 v4 v5 v6 v7 v8 using fun x : C => exists_bump_of_isCompact hP hC (h x x.2) (hB x) (hxB x)
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover O v5 fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, v6 ⟨x, hx⟩⟩
  exact exists_cutoff_of_bumps hP t (fun x => x.1 ∈ D₁) v1 v2 v3 v4 v5 v7 v8 ht hB₀ hB₁

end Perturbation

/-! ## 2. The class of the end-blind multisections -/

open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor
open Polyfold.GCT.VectorBundle Polyfold.StrongBundle Polyfold.SBLocalization
open BuildingDisks NodedSurface ChartData Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃))

variable {a} in
/-- The functions of the class at `x` are closed under operations which are defined for sc-smooth functions. -/
theorem fn_op₂ {β β' : a.S.A.Obj → ℝ} {x : a.S.A.Obj} (h : (ebClass a).fn β x) (h' : (ebClass a).fn β' x) (σ : ℝ → ℝ → ℝ)
    (hσ : ∀ V : Set a.S.A.Obj, a.S.A.X.PObj.IsScSmoothOn realPolyfold β V → a.S.A.X.PObj.IsScSmoothOn realPolyfold β' V → a.S.A.X.PObj.IsScSmoothOn realPolyfold (fun y => σ (β y) (β' y)) V) :
    (ebClass a).fn (fun y => σ (β y) (β' y)) x := by
  obtain ⟨T⟩ := ChartTriv.nonempty a x
  obtain ⟨L, V, h1, h2, h3⟩ := (ebClass_fn_iff T T.i.X.isDiscs_chart).1 h
  obtain ⟨L', V', h1', h2', h3'⟩ := (ebClass_fn_iff T T.i.X.isDiscs_chart).1 h'
  have hVV := h1.inter h1'
  have k := h3.mono (le_max_left L L') hVV inter_subset_left
  have k' := h3'.mono (le_max_right L L') hVV inter_subset_right
  exact (ebClass_fn_iff T T.i.X.isDiscs_chart).2 ⟨max L L', V ∩ V', hVV, ⟨h2, h2'⟩, hσ _ k.smooth k'.smooth, fun y hy y' hy' hyy => congrArg₂ σ (k.same y hy y' hy' hyy) (k'.same y hy y' hy' hyy)⟩

/-- The functions of the class with the local form, as germs of functions on `|X|`. -/
def OrbitFn (f : a.S.A.X.OrbitSpace → ℝ) (z : a.S.A.X.OrbitSpace) : Prop := ∀ y, a.S.A.X.π y = z → (ebClass a).fn (f ∘ a.S.A.X.π) y ∧ HasCoreRep a (f ∘ a.S.A.X.π) y

theorem isSmoothClass_orbitFn : IsSmoothClass (OrbitFn a) where
  const c z y _ := ⟨(ebClass_witness (a := a) univ).2 c y, hasCoreRep_const c y⟩
  add h h' y hy := ⟨fn_op₂ (h y hy).1 (h' y hy).1 (· + ·) fun _ k k' => LocalPart.real_add k k', (h y hy).2.comp₂ (h' y hy).2 (σ := (· + ·)) (contDiff_fst.add contDiff_snd)⟩
  mul h h' y hy := ⟨fn_op₂ (h y hy).1 (h' y hy).1 (· * ·) fun _ k k' => LocalPart.real_mul k k', (h y hy).2.comp₂ (h' y hy).2 (σ := (· * ·)) (contDiff_fst.mul contDiff_snd)⟩
  comp {_ _ σ} hσ h y hy := ⟨fn_op₂ (h y hy).1 (h y hy).1 (fun s _ => σ s) fun _ k _ => LocalPart.comp_contDiff k hσ, (h y hy).2.comp hσ⟩
  congr := by
    rintro f g z h he y rfl
    have he' : ∀ᶠ y' in 𝓝 y, (g ∘ a.S.A.X.π) y' = (f ∘ a.S.A.X.π) y' := a.S.A.X.continuous_π.continuousAt.eventually he
    refine ⟨?_, (h y rfl).2.congr he'⟩
    obtain ⟨T⟩ := ChartTriv.nonempty a y
    obtain ⟨L, V, h1, h2, h3⟩ := (ebClass_fn_iff T T.i.X.isDiscs_chart).1 (h y rfl).1
    obtain ⟨W, w1, w2, w3⟩ := _root_.mem_nhds_iff.1 he'
    have k := h3.mono le_rfl (h1.inter w2) inter_subset_left
    exact (ebClass_fn_iff T T.i.X.isDiscs_chart).2 ⟨L, V ∩ W, h1.inter w2, ⟨h2, w3⟩, k.smooth.congr fun y hy => (w1 hy.2).symm, fun y hy y' hy' hyy => (w1 hy.2).trans ((k.same y hy y' hy' hyy).trans (w1 hy'.2).symm)⟩

theorem separates_orbitFn (z : a.S.A.X.OrbitSpace) : Separates (OrbitFn a) z := by
  obtain ⟨x, rfl⟩ := a.S.A.X.surjective_π z
  obtain ⟨i, ι, f, h1, h2, h3, h4, h5, h6⟩ := exists_fns x
  let F : ι → a.S.A.X.OrbitSpace → ℝ := fun k z => f k (Function.surjInv a.S.A.X.surjective_π z)
  have hF : ∀ k y, F k (a.S.A.X.π y) = f k y := fun k y => h4 k _ _ (Function.surjInv_eq a.S.A.X.surjective_π _)
  have hU := a.S.A.X.proposition_7_1_8 _ (isOpen_chartDom (a := a) i)
  have hF' : ∀ k, F k ∘ a.S.A.X.π = f k := fun k => funext (hF k)
  have hmem : ∀ y, a.S.A.X.π y ∈ a.S.A.X.π '' chartDom a i → y ∈ chartDom a i := fun y hy => by
    have := isSaturated_chartDom (a := a) i
    exact this ▸ hy
  refine ⟨_, ι, F, hU, mem_image_of_mem _ h1, fun k y => h2 k _, fun k => (hF k x).trans (h3 k), fun k => ?_, fun k z hz y hy => ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := (h5 k y hy).1
    have hc : ContinuousAt (F k ∘ a.S.A.X.π) y := by rw [hF']; exact v3.continuousOn.continuousAt (v1.mem_nhds v2)
    have hq : ContinuousAt (F k) (a.S.A.X.π y) := by
      rw [ContinuousAt, ← (show IsOpenMap a.S.A.X.π from fun s hs => a.S.A.X.proposition_7_1_8 s hs).map_nhds_eq a.S.A.X.continuous_π.continuousAt, tendsto_map'_iff]
      exact hc
    exact hq.continuousWithinAt
  · subst hy
    rw [hF']
    exact h5 k y (hmem y hz)
  · rintro _ ⟨y, hy, rfl⟩ h
    exact h6 y hy fun k => (hF k y).symm.trans (h k)

/-- **Cut-off functions of the class of the end-blind multisections, with the local form**: along a compact set `C` there is, for closed disjoint `D₀`, `D₁`, a function `χ` as in `HasCutoffs` which is, near every point of `V`, a smooth function of finitely
many functions `F((r, e^{-2πiϑ}, (ã, v)), ũ)` with `F` smooth on every level for a compact part of the core. -/
theorem exists_cutoff_ebClass {C D₀ D₁ : Set a.S.A.Obj} (hC : IsCompact (a.S.A.X.π '' C)) (hD₀s : a.S.A.X.IsSaturated D₀) (hD₀ : IsClosed D₀) (hD₁s : a.S.A.X.IsSaturated D₁) (hD₁ : IsClosed D₁)
    (hD : Disjoint D₀ D₁) : ∃ (V : Set a.S.A.Obj) (χ : a.S.A.Obj → ℝ), IsOpen V ∧ a.S.A.X.IsSaturated V ∧ C ⊆ V ∧ (∀ φ : a.S.A.Mor, χ (a.S.A.X.tgt φ) = χ (a.S.A.X.src φ)) ∧
      (∀ x ∈ V, (ebClass a).fn χ x ∧ HasCoreRep a χ x) ∧ (∀ x ∈ V, χ x ∈ Icc (0 : ℝ) 1) ∧ (∃ O : Set a.S.A.Obj, IsOpen O ∧ D₀ ⊆ O ∧ ∀ x ∈ O ∩ V, χ x = 0) ∧
      ∃ O : Set a.S.A.Obj, IsOpen O ∧ D₁ ⊆ O ∧ ∀ x ∈ O ∩ V, χ x = 1 := by
  have : ParacompactSpace a.S.A.X.OrbitSpace := a.S.paracompact
  have hdis : Disjoint (a.S.A.X.π '' D₀) (a.S.A.X.π '' D₁) := disjoint_left.2 fun z hz hz' => by
    obtain ⟨y, hy, rfl⟩ := hz
    have hy' : y ∈ a.S.A.X.π ⁻¹' (a.S.A.X.π '' D₁) := hz'
    rw [show a.S.A.X.π ⁻¹' (a.S.A.X.π '' D₁) = D₁ from hD₁s] at hy'
    exact disjoint_left.1 hD hy hy'
  obtain ⟨V, χ, h1, h2, h3, h4, ⟨O, o1, o2, o3⟩, O', o1', o2', o3'⟩ := exists_cutoff_of_separating (isSmoothClass_orbitFn a) hC (fun z _ => separates_orbitFn a z)
    (a.S.A.X.isClosed_image_π_of_isSaturated hD₀s hD₀) (a.S.A.X.isClosed_image_π_of_isSaturated hD₁s hD₁) hdis
  have hc := a.S.A.X.continuous_π
  exact ⟨a.S.A.X.π ⁻¹' V, χ ∘ a.S.A.X.π, h1.preimage hc, EpGroupoid.isSaturated_preimage_π _ V, fun x hx => h2 (mem_image_of_mem _ hx), fun φ => congrArg χ (a.S.A.X.π_eq_π_iff.2 ⟨φ, rfl, rfl⟩).symm,
    fun x hx => h3 _ hx x rfl, fun x hx => h4 _ hx, ⟨_, o1.preimage hc, fun x hx => o2 (mem_image_of_mem _ hx), fun x hx => o3 _ hx⟩, _, o1'.preimage hc, fun x hx => o2' (mem_image_of_mem _ hx), fun x hx => o3' _ hx⟩

/-- **The class of the end-blind multisections has cut-off functions along compact sets.** -/
theorem hasCutoffs_ebClass : (ebClass a).HasCutoffs := by
  intro C D₀ D₁ _ hC hD₀s hD₀ hD₁s hD₁ hD
  obtain ⟨V, χ, h1, h2, h3, h4, h5, h6, ⟨O, o1, o2, o3⟩, O', o1', o2', o3'⟩ := exists_cutoff_ebClass a hC hD₀s hD₀ hD₁s hD₁ hD
  exact ⟨V, χ, h1, h2, h3, fun φ _ => h4 φ, fun x hx => (h5 x hx).1, h6, ⟨O, o1, inter_subset_right.trans o2, o3⟩, O', o1', inter_subset_right.trans o2', o3'⟩

end SFT
