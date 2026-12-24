import GWMemoir.General.ConstantIntegralSuborbifold
import GWMemoir.General.Theorem112AllPerturbations

/-!
# The integral over the solution set of a transversal section, for the trivial multisection

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, and the integration theory of Theorem 16.6.6 of the book.  Let the
section `f` be transversal to the zero section, so that the solution set `S(f)` with the weight function `1` (the multisection `λ = 0`) is one of the
solution sets of the theorem.  If the isotropy groups at the solutions are trivial and an sc-smooth map `ev` maps `S(f)` bijectively, and with the
orientation given by `o`, to a closed oriented manifold `M`, then `∫_{S(f)} θ = ∫_M η` whenever `θ = ev^*η` on the tangent spaces of `S(f)`.

* `weight_zeroMultisection`, `mem_supp_zeroMultisection`: the weight function is `1` at the solutions and `0` elsewhere;
* `exists_orTangent_of_mem_support`: the oriented tangent spaces of the canonical orientation are the kernels with the orientation given by `o`;
* `modelFormValue`: the values of a form on the polyfold, read on a model;
* **`integral_eq_orientedIntegral_of_zeroMultisection`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Module Polyfold Polyfold.EpGroupoid Polyfold.SBLocalization Polyfold.PolyfoldClass Polyfold.StrongPolyfoldBundle

noncomputable section

namespace GWMemoir.General

variable {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z} {c : StrongPolyfoldBundle p} {s : FredholmSection c}
  (o : OrientationRep s) {k : ℕ} (M : ModelSolutionSet o.a k) (hΛ : M.Λ = zeroMultisection o.a.S.A)

include hΛ in
lemma weight_zeroMultisection (y : o.a.S.A.Obj) [Decidable (IsZeroAt o.a.S.A.P o.a.F y)] :
    ((M.Λ (o.a.F y) : ℚ≥0) : ℚ) = if IsZeroAt o.a.S.A.P o.a.F y then 1 else 0 := by
  have h : o.a.S.A.P (o.a.F y) = y := o.a.isSection_F y
  rw [hΛ, zeroMultisection, h]
  by_cases hy : IsZeroAt o.a.S.A.P o.a.F y
  · rw [if_pos hy, if_pos (show o.a.F y = fiberZero o.a.S.A.P y from hy)]; rfl
  · rw [if_neg hy, if_neg (show ¬o.a.F y = fiberZero o.a.S.A.P y from hy)]; rfl

include hΛ in
/-- **The support of the weight function is the solution set.** -/
theorem mem_supp_zeroMultisection {y : o.a.S.A.Obj} : y ∈ EpGroupoid.supp (fun z => (M.Λ (o.a.F z) : ℚ)) ↔ IsZeroAt o.a.S.A.P o.a.F y := by
  classical
  change 0 < ((M.Λ (o.a.F y) : ℚ≥0) : ℚ) ↔ _
  rw [weight_zeroMultisection o M hΛ]
  split_ifs with h <;> simp [h]

include hΛ in
/-- A solution in the model corresponds to a solution in `Z`. -/
theorem γ_mem_solutionSet {y : o.a.S.A.Obj} (hy : y ∈ EpGroupoid.supp (fun z => (M.Λ (o.a.F z) : ℚ))) :
    o.a.S.γ (o.a.S.A.X.π y) ∈ s.1.solutionSet := by
  rw [← o.ha, o.a.solutionSet_eq]
  exact ⟨y, (mem_supp_zeroMultisection o M hΛ).1 hy, rfl⟩

include hΛ in
/-- Every solution in `Z` comes from the model. -/
theorem exists_γ_eq {z : Z} (hz : z ∈ s.1.solutionSet) :
    ∃ y ∈ EpGroupoid.supp (fun z => (M.Λ (o.a.F z) : ℚ)), o.a.S.γ (o.a.S.A.X.π y) = z := by
  rw [← o.ha, o.a.solutionSet_eq] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨y, (mem_supp_zeroMultisection o M hΛ).2 hy, rfl⟩

/-- **The oriented tangent spaces of the canonical orientation** are the tangent spaces of the sheets with the orientation given by `o`. -/
theorem exists_orTangent_of_mem_support (hc : IsCanonicalFor M.Λ o.hF.2 o.hsec o.o (k + 1) M.T) {y : o.a.S.A.Obj}
    (hy : y ∈ EpGroupoid.supp (fun z => (M.Λ (o.a.F z) : ℚ))) {g : o.a.S.A.X.PObj.OrTangent} (hg : g ∈ (o.a.S.A.X.smoothPart M.T y).support) :
    ∃ (K : KernelBranching o.a.S.A o.a.F M.Λ y) (i : K.ι), y ∈ K.M i ∧ g = K.orTangent o.hF.2 o.hsec o.o i y := by
  classical
  by_cases hys : y ∈ o.a.S.A.X.PObj.smoothSet
  · rw [EpGroupoid.smoothPart_of_mem hys] at hg
    obtain ⟨K, hf, hn, hR⟩ := hc.2 y hy
    rw [hR y (K.toOrientedTame hf hn).mem_U hys] at hg
    obtain ⟨i, hi, hgi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hg)
    have h1 := Finset.mem_singleton.1 (Finsupp.support_single_subset hgi)
    refine ⟨K, i, (Finset.mem_filter.1 hi).2, h1.trans ?_⟩
    exact KernelBranching.tangent_cast_aux (hn i) (K.orient hf i) y
  · rw [EpGroupoid.smoothPart_of_notMem hys] at hg
    simp at hg

/-- The value on `v` of a form `θ` on the polyfold, read on the model `P` of the polyfold. -/
def modelFormValue {Z : Type 1} [TopologicalSpace Z] {𝒵 : PolyfoldClass Z} (P : PolyfoldStructure Z) (hP : ⟦P⟧ = 𝒵) {n : ℕ} (θ : ScForm 𝒵 n)
    (v : Fin n → P.X.X.PObj.TangentSpace) : ℝ := (P.X.epFormsInftyEval n).ev (ScForm.toStructure P hP θ) v

section Integral

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [CompactSpace N] [T2Space N]
  {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ N)

include hΛ in
/-- **`∫_{S(f)} θ = ∫_N η`** for the solution set `S(f)` with the weight function `1` and the orientation given by `o`, if the isotropy groups at the
solutions are trivial, `ev` is a bijection from `S(f)` onto `N` which preserves the orientation, and `θ = ev^*η` on the tangent spaces of `S(f)`. -/
theorem integral_eq_orientedIntegral_of_zeroMultisection (ha : ⟦o.a⟧ = s.1) (hc : IsCanonicalFor M.Λ o.hF.2 o.hsec o.o (k + 1) M.T)
    {ev : o.a.S.A.Obj → X} (hev : o.a.S.A.X.PObj.IsScSmoothMap (manifoldMPolyfold I N h) ev)
    (hinv : ∀ φ : o.a.S.A.Mor, ev (o.a.S.A.X.src φ) = ev (o.a.S.A.X.tgt φ))
    (hiso : ∀ y, o.a.S.γ (o.a.S.A.X.π y) ∈ s.1.solutionSet → Subsingleton (o.a.S.A.X.Isotropy y))
    (hinj : ∀ y y', o.a.S.γ (o.a.S.A.X.π y) ∈ s.1.solutionSet → o.a.S.γ (o.a.S.A.X.π y') ∈ s.1.solutionSet → ev y = ev y' →
      o.a.S.γ (o.a.S.A.X.π y) = o.a.S.γ (o.a.S.A.X.π y'))
    (hsurj : ∀ q, ∃ y, o.a.S.γ (o.a.S.A.X.π y) ∈ s.1.solutionSet ∧ ev y = q)
    (b : Basis (Fin (k + 1)) ℝ F) {ω₀ : TangentOrientation I N (k + 1)} {τ : ManifoldForm I N (k + 1)} (hτ : OrientedByForm ω₀ τ)
    {η : ManifoldForm I N (k + 1)} (hη : ManifoldForm.ContMDiffForm I ∞ η) (θ : ScForm c.polyfold (k + 1))
    (hθ : ∀ S : Set o.a.S.A.Obj, o.a.S.A.X.PObj.IsSmoothSubmanifold S → (∀ y ∈ S, o.a.S.γ (o.a.S.A.X.π y) ∈ s.1.solutionSet) → ∀ y ∈ S,
      ∀ v : Fin (k + 1) → o.a.S.A.X.PObj.TangentSpace, (∀ i, v i ∈ o.a.S.A.X.PObj.submanifoldTangent S y) →
        modelFormValue o.a.S.toPolyfoldStructure (toPolyfoldStructure_mem o.a.hS) θ v =
          valueAt η (h (ev y)) fun i => imageVec h hev (v i))
    (hor : ∀ (x : o.a.S.A.Obj) (K : KernelBranching o.a.S.A o.a.F (zeroMultisection o.a.S.A) x) (i : K.ι) (y : o.a.S.A.Obj), y ∈ K.M i →
      o.a.S.γ (o.a.S.A.X.π y) ∈ s.1.solutionSet →
      ∀ v : Fin (k + 1) → o.a.S.A.X.PObj.TangentSpace, (∀ j, v j ∈ o.a.S.A.X.PObj.submanifoldTangent (K.M i) y) →
        ((K.orTangent o.hF.2 o.hsec o.o i y).IsPos v ↔ IsPositiveBasis (tangentOrToModel (ω₀ (h (ev y)))) fun j => imageVec h hev (v j))) :
    (M.toOrientedPerturbation ha).integral θ = orientedIntegral b ω₀ η := by
  classical
  have hsupp := fun {y} => γ_mem_solutionSet o M hΛ (y := y)
  rw [← ScForm.mk_toStructure o.a.S.toPolyfoldStructure (toPolyfoldStructure_mem o.a.hS) θ]
  refine (M.toCompact.integral_mk_rep M.orientedRep rfl _).trans ?_
  refine tameBranchedIntegral_eq_orientedIntegral h (o.a.S.toPolyfoldStructure.X.epFormsInftyEval (k + 1)) (Nat.succ_pos k) _ _ _ _ _ hev hinv ?_ ?_ ?_ ?_ b hτ hη
    ?_ ?_
  · intro y hy
    exact (weight_zeroMultisection o M hΛ y).trans (if_pos ((mem_supp_zeroMultisection o M hΛ).1 hy))
  · exact fun y hy => hiso y (hsupp hy)
  · exact fun y hy y' hy' e => o.a.S.γ.injective (hinj y y' (hsupp hy) (hsupp hy') e)
  · intro q
    obtain ⟨y, hy, e⟩ := hsurj q
    obtain ⟨y', hy', e'⟩ := exists_γ_eq o M hΛ hy
    have hπ : o.a.S.A.X.π y' = o.a.S.A.X.π y := o.a.S.γ.injective e'
    obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 hπ
    have h1 : ev y' = ev y := by rw [← hs, ← ht]; exact hinv φ
    exact ⟨y', hy', h1.trans e⟩
  · exact fun S hS hSs y hy v hv => hθ S hS (fun z hz => hsupp (hSs hz)) y hy v hv
  · intro y hy g hg v hv
    obtain ⟨K, i, hyi, rfl⟩ := exists_orTangent_of_mem_support o M hc hy hg
    have key : ∀ (Λ : o.a.S.A.W → ℚ≥0) (_ : Λ = zeroMultisection o.a.S.A) (K : KernelBranching o.a.S.A o.a.F Λ y) (i : K.ι), y ∈ K.M i →
        (∀ j, v j ∈ o.a.S.A.X.PObj.submanifoldTangent (K.M i) y) →
        ((K.orTangent o.hF.2 o.hsec o.o i y).IsPos v ↔ IsPositiveBasis (tangentOrToModel (ω₀ (h (ev y)))) fun j => imageVec h hev (v j)) := by
      rintro _ rfl K i hyi hv
      exact hor y K i y hyi (hsupp hy) v hv
    exact key _ hΛ K i hyi hv

end Integral

end GWMemoir.General
