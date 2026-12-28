import SFT.MarkedInvariance.UnionCoords
import SFT.MarkedInvariance.UnionValues
import SFT.Marked.FloorNumbers
import SFT.Marked.FormSplit
import SFT.Marked.ProductSheet
import SFT.Invariance.SheetOperator

/-!
# The forms along the sheets of solutions

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§8.3 and 15.2; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4.

* `StrictAlong.comp`, `StrictAlong.eq_of_eventuallyEq`: the chain rule along a submanifold, and the equality of the derivatives of two maps which agree on it.
* `wordForm_along`: if the values `m` on `N` are those of `m' ∘ f`, then `Ω_w(m) = f^*Ω_w(m')` on the tangent vectors of `N`.
* **`PerturbationOver.exists_solution_sheet`**: for each branch `L` at a solution with one floor there is a submanifold of solutions with one floor whose tangent space contains `ker L`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

universe u

namespace SFT

open NodedSurface Building

/-! ## 1. Maps and forms along a submanifold -/

section Along

variable {X Y Z : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {S : MPolyfold Z}
  {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {N : Set X} {k : ℕ}

/-- **The chain rule along a submanifold.** -/
theorem StrictAlong.comp {F : X → G} {T : P.TangentSpace → G} {y : X} (h : StrictAlong P N F T y) (hy : y ∈ N) {g : G → G'} {g' : G →L[ℝ] G'} (hg : HasStrictFDerivAt g g' (F y)) : StrictAlong P N (fun a => g (F a)) (fun α => g' (T α)) y := fun φ hφ hyφ => by
  obtain ⟨D, h1, h2⟩ := h φ hφ hyφ
  refine ⟨g'.comp D, fun α hα => congrArg g' (h1 α hα), fun ε hε => ?_⟩
  obtain ⟨V₁, hV₁, hy₁, h3⟩ := h2 1 one_pos
  have hC : 0 < 1 + ‖D‖ := by positivity
  have hb : ∀ a ∈ N ∩ V₁, ∀ b ∈ N ∩ V₁, ‖F a - F b‖ ≤ (1 + ‖D‖) * ‖φ a - φ b‖ := fun a ha b hb => by
    have h4 := norm_add_le (F a - F b - D (φ a - φ b)) (D (φ a - φ b))
    rw [sub_add_cancel] at h4
    calc ‖F a - F b‖ ≤ _ := h4
      _ ≤ 1 * ‖φ a - φ b‖ + ‖D‖ * ‖φ a - φ b‖ := add_le_add (h3 a ha b hb) (D.le_opNorm _)
      _ = _ := by ring
  have hF : Tendsto F (𝓝[N] y) (𝓝 (F y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h5 : Tendsto (fun a => (1 + ‖D‖) * ‖φ a - φ y‖) (𝓝[N] y) (𝓝 0) := by
      have h6 : ContinuousAt φ y := φ.continuousOn_toFun.continuousAt (φ.isOpen_source.mem_nhds hyφ)
      have h7 : Tendsto (fun a => (1 + ‖D‖) * ‖φ a - φ y‖) (𝓝 y) (𝓝 ((1 + ‖D‖) * ‖φ y - φ y‖)) := ((h6.tendsto.sub_const _).norm).const_mul _
      rw [sub_self, norm_zero, mul_zero] at h7
      exact h7.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h5
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV₁.mem_nhds hy₁)] with a ha hV
    exact hb a ⟨ha, hV⟩ y ⟨hy, hy₁⟩
  have h8 := (Asymptotics.isLittleO_iff.1 hg.isLittleO) (c := ε / (2 * (1 + ‖D‖))) (by positivity)
  obtain ⟨W', hWo', hyW', hsub⟩ : ∃ W', IsOpen W' ∧ F y ∈ W' ∧ W' ×ˢ W' ⊆ {p : G × G | ‖g p.1 - g p.2 - g' (p.1 - p.2)‖ ≤ ε / (2 * (1 + ‖D‖)) * ‖p.1 - p.2‖} := by
    obtain ⟨W₁, W₂, h9, h10, h11, h12, h13⟩ := mem_nhds_prod_iff'.1 h8
    exact ⟨W₁ ∩ W₂, h9.inter h11, ⟨h10, h12⟩, (prod_mono inter_subset_left inter_subset_right).trans h13⟩
  obtain ⟨V₂, hV₂, hy₂, h9⟩ := mem_nhdsWithin.1 (hF (hWo'.mem_nhds hyW'))
  obtain ⟨V₃, hV₃, hy₃, h10⟩ := h2 (ε / (2 * (‖g'‖ + 1))) (by positivity)
  refine ⟨V₁ ∩ V₂ ∩ V₃, (hV₁.inter hV₂).inter hV₃, ⟨⟨hy₁, hy₂⟩, hy₃⟩, fun a ha b hb' => ?_⟩
  have e1 : ‖g (F a) - g (F b) - g' (F a - F b)‖ ≤ ε / (2 * (1 + ‖D‖)) * ‖F a - F b‖ := hsub (mk_mem_prod (h9 ⟨ha.2.1.2, ha.1⟩) (h9 ⟨hb'.2.1.2, hb'.1⟩))
  have e2 := hb a ⟨ha.1, ha.2.1.1⟩ b ⟨hb'.1, hb'.2.1.1⟩
  have e3 := h10 a ⟨ha.1, ha.2.2⟩ b ⟨hb'.1, hb'.2.2⟩
  have e4 : g (F a) - g (F b) - (g'.comp D) (φ a - φ b) = (g (F a) - g (F b) - g' (F a - F b)) + g' (F a - F b - D (φ a - φ b)) := by
    rw [ContinuousLinearMap.comp_apply, map_sub g' (F a - F b)]; abel
  rw [e4]
  calc _ ≤ ‖g (F a) - g (F b) - g' (F a - F b)‖ + ‖g' (F a - F b - D (φ a - φ b))‖ := norm_add_le _ _
    _ ≤ ε / (2 * (1 + ‖D‖)) * ((1 + ‖D‖) * ‖φ a - φ b‖) + (‖g'‖ + 1) * (ε / (2 * (‖g'‖ + 1)) * ‖φ a - φ b‖) := by
        refine add_le_add (e1.trans (mul_le_mul_of_nonneg_left e2 (by positivity))) ((g'.le_opNorm _).trans (mul_le_mul (by linarith) e3 (norm_nonneg _) (by positivity)))
    _ = ε * ‖φ a - φ b‖ := by
        have : ‖g'‖ + 1 ≠ 0 := by positivity
        field_simp; ring

/-- **Two maps which agree on a submanifold have the same derivative on its tangent vectors.** -/
theorem StrictAlong.eq_of_eventuallyEq (hN : P.IsSubmanifoldOfDim N k) {y : X} (hy : y ∈ N) (hred : ∀ α ∈ P.submanifoldTangent N y, P.IsReducedVec y α) {F F' : X → G} {T T' : P.TangentSpace → G}
    (h : StrictAlong P N F T y) (h' : StrictAlong P N F' T' y) (he : ∀ᶠ z in 𝓝[N] y, F z = F' z) {α : P.TangentSpace} (hα : α ∈ P.submanifoldTangent N y) : T α = T' α := by
  obtain ⟨V, hV, hyV, ⟨c⟩⟩ := P.exists_graphChart hN hy
  have hN' := hN.inter_isOpen hV
  have hy' : y ∈ N ∩ V := ⟨hy, hyV⟩
  have hT : P.submanifoldTangent (N ∩ V) y = P.submanifoldTangent N y := submanifoldTangent_inter_isOpen hV hyV
  have hd := dom_mem_nhds c hN'.1 hy' (by rw [hT]; exact hred)
  have hα' : α ∈ P.submanifoldTangent (N ∩ V) y := hT.symm ▸ hα
  obtain ⟨A, h1, h2⟩ := (h.mono inter_subset_left).exists_hasDerivAt c hy' hd
  obtain ⟨A', h1', h2'⟩ := (h'.mono inter_subset_left).exists_hasDerivAt c hy' hd
  obtain ⟨w, hw⟩ : chartVec c.isChart α ∈ range (c.L y) := by rw [c.range_L y hy']; exact ⟨α, hα', rfl⟩
  obtain ⟨-, -, hmem, hcont⟩ := graphChart_curve c hy' hd w
  have h3 := (tendsto_nhdsWithin_iff.2 ⟨hcont, hmem.mono fun _ h => h.1⟩).eventually he
  have h4 := (h2 w).unique ((h2' w).congr_of_eventuallyEq h3)
  rw [← h1 w α hα' hw.symm, h4, h1' w α hα' hw.symm]

variable {ι : Type*} {d : ι → ℕ} {O : Set X}

/-- **The form `Ω_w` along a submanifold**, if the values are those of `m' ∘ f`. -/
theorem wordForm_along {m : X → Multiset Y} {m' : Z → Multiset Y} (hm : IsFiniteValued P Q m) (hm' : IsFiniteValued S Q m') {f : X → Z} (hf : P.IsScSmoothOn S f O) (h : ∀ z ∈ N, z ∈ O → m z = m' (f z)) (Θ : ∀ i, FormFam Q (d i)) (w : List ι)
    (x : P.Level 1) (hx : P.levelVal 1 x ∈ O) (hN : P.IsSubmanifoldOfDim N k) (hy : P.levelVal 1 x ∈ N) (hred : ∀ α ∈ P.submanifoldTangent N (P.levelVal 1 x), P.IsReducedVec (P.levelVal 1 x) α)
    (α : Fin (wordDeg d w) → P.tangentFiber x) (hα : ∀ i, (α i).1 ∈ P.submanifoldTangent N (P.levelVal 1 x)) : wordForm hm Θ w x α = pullOn hf (wordForm hm' Θ w) x hx α := by
  obtain ⟨V, hV⟩ := exists_submodule_tangentFiber hN x hy
  obtain ⟨T⟩ := hm (P.levelVal 1 x)
  obtain ⟨T₁⟩ := hm' (f (P.levelVal 1 x))
  have h1 := Numbering.form_eq_along T (T₁.compOn hf hx) Θ w x T.mem (T₁.compOn hf hx).mem hN hy hred (fun z hz _ hz' => h z hz hz'.1) V fun v hv => (hV v).1 hv
  have h2 := congrArg (fun a : V [⋀^Fin (wordDeg d w)]→ₗ[ℝ] ℝ => a fun i => ⟨α i, (hV _).2 (hα i)⟩) h1
  rw [wordForm_eq hm Θ w T x T.mem, pullOn_wordForm hm' hf Θ w x hx T₁]
  exact h2

/-- `extProd` of two forms, pulled back by a linear map. -/
theorem extProd_comp {A B V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [AddCommGroup V] [Module ℝ V] {p q r : ℕ} (h : p + q = r) (α : A → A [⋀^Fin p]→ₗ[ℝ] ℝ) (β : B → B [⋀^Fin q]→ₗ[ℝ] ℝ) (y : A × B)
    (T : V →ₗ[ℝ] A × B) : (extProd h α β y).compLinearMap T = (altWedge ((α y.1).compLinearMap (LinearMap.fst ℝ A B ∘ₗ T)) ((β y.2).compLinearMap (LinearMap.snd ℝ A B ∘ₗ T))).domDomCongr (finCongr h) := by
  subst h
  exact altWedge_compLinearMap _ _ T

end Along

/-! ## 2. The sheets of solutions -/

section Sheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **A sheet of solutions for each branch.** Let `y` lie over a solution with one floor and `W` be a neighbourhood of `y`. For each operator `L` of the linearization at `y` there is a submanifold `N ⊆ W` through `y` which consists of objects over solutions with one floor, and `ker L ⊆ T_yN`. -/
theorem PerturbationOver.exists_solution_sheet (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {y : R.S.A.X.PObj.Level 1} (hy : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y))
    {W : Set R.S.A.Obj} (hW : W ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 y)) {L : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 y}} (hL : L ∈ (linearization R.F (pullΛ R Λ) y).support) :
    ∃ (m : ℕ) (N : Set R.S.A.Obj), R.S.A.X.PObj.IsSubmanifoldOfDim N m ∧ R.S.A.X.PObj.levelVal 1 y ∈ N ∧ N ⊆ W ∧ (∀ α ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 y), R.S.A.X.PObj.IsReducedVec (R.S.A.X.PObj.levelVal 1 y) α) ∧
      (∀ z ∈ N, IsOneSol R 𝒰 Λ z) ∧ ∀ v : R.S.A.X.PObj.tangentFiber y, L v = 0 → v.1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 y) := by
  let P := R.S.A.X.PObj
  let b := P.levelVal 1 y
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨γ, h1, h2, h3⟩ := hy
  have hd0 : P.degIndex b = 0 := (degIndex_eq_top h1).trans h2
  have hc : b ∈ classPart R 𝒰 γ.cls := by
    change R.g b ∈ 𝒰 ∩ classSet δ γ.cls
    rw [h1]
    exact ⟨h3.1, mem_classSet_iff.2 rfl⟩
  have hpos : 0 < pullΛ R Λ (R.F b) := by rw [pullΛ_section hR R.hF.1.1 Λ h1]; exact h3.2
  obtain ⟨K⟩ := h.nonempty_kernelBranching hF hft hc hpos
  obtain ⟨i₀, hi₀⟩ := (LocalBranchingStructure.mem_supp_iff K.toLocalBranchingStructure K.mem_U).1 (show b ∈ EpGroupoid.supp fun z => (pullΛ R Λ (R.F z) : ℚ) from by change (0 : ℚ) < (pullΛ R Λ (R.F b) : ℚ); exact_mod_cast hpos)
  obtain ⟨a, ha, hT⟩ := exists_sheet_of_mem_support hF K K.mem_U (K.smooth i₀ _ hi₀) hL
  have hnear : ∀ᶠ z in 𝓝 b, z ∈ W ∧ z ∈ classPart R 𝒰 γ.cls ∧ P.degIndex z = 0 := by
    filter_upwards [hW, h.isOpen_classPart.mem_nhds hc, lemma_2_4_3 P b] with z h1 h2 h3
    exact ⟨h1, h2, Nat.le_zero.1 (h3.trans_eq hd0)⟩
  obtain ⟨V, hVs, hV, hbV⟩ := _root_.mem_nhds_iff.1 hnear
  have hT' : P.submanifoldTangent (K.M a ∩ V) b = P.submanifoldTangent (K.M a) b := submanifoldTangent_inter_isOpen hV hbV
  refine ⟨_, K.M a ∩ V, (K.isSubmanifoldOfDim a).inter_isOpen hV, ⟨ha, hbV⟩, fun z hz => (hVs hz.2).1, fun α hα => ?_, fun z hz => ?_, fun v hv => ?_⟩
  · have h4 : P.levelVal 1 (P.tangentProj α) = b := levelVal_tangentProj_of_mem hα
    have h5 := MPolyfold.isReducedVec_of_degIndex_eq_zero (isTame_rep R) (x := P.tangentProj α) (h4.symm ▸ K.smooth a _ ha) (h4.symm ▸ hd0) (α := α) rfl
    rwa [h4] at h5
  · obtain ⟨-, h6, h7⟩ := hVs hz.2
    have h8 : (0 : ℚ) < (pullΛ R Λ (R.F z) : ℚ) := (LocalBranchingStructure.mem_supp_iff K.toLocalBranchingStructure (K.subset_U a hz.1)).2 ⟨a, hz.1⟩
    obtain ⟨T⟩ := ChartTriv.nonempty R z
    have h9 : R.g z = buildingClass δ (T.bld z) := (buildingClass_bld T T.mem).symm
    refine ⟨_, h9, (degIndex_eq_top h9).symm.trans h7, h9 ▸ h6.1, ?_⟩
    rw [← pullΛ_section hR R.hF.1.1 Λ h9]
    exact_mod_cast h8
  · change v.1 ∈ P.submanifoldTangent (K.M a ∩ V) b
    rw [hT']
    exact hT.superset ⟨v, hv, rfl⟩

end Sheets

end SFT
