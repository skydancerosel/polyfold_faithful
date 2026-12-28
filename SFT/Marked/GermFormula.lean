import SFT.Marked.SignedGerm
import SFT.Marked.PartIntegral
import SFT.Marked.BranchFrames

/-!
# The product formula for the integrals over the sheets near a point of a face

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.3, 9.5 and 15.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 18.4.

Let `f₀`, `f₁` be sc-smooth maps near a point `x`, and let oriented submanifolds `Nᵢ ∋ x`, `Mⱼ ∋ f₀(x)`, `M'ₖ ∋ f₁(x)` with positive weights be given whose oriented tangent spaces are those of the weighted branches of a perturbed section.

* `SheetSplit`: at the point `a` the weighted oriented branches are the products of those at `f₀(a)` and `f₁(a)`.
* **`exists_germ_formula`**: then, for forms `ω = ∑ᵣ cᵣ f₀^*αᵣ ∧ f₁^*βᵣ` and small Borel sets `K₀`, `K₁`,
  `∑ᵢ σᵢ ∫_{Nᵢ ∩ f₀⁻¹(K₀) ∩ f₁⁻¹(K₁)} ω = s ∑ᵣ cᵣ (∑ⱼ τⱼ ∫_{Mⱼ ∩ K₀} αᵣ)(∑ₖ ρₖ ∫_{M'ₖ ∩ K₁} βᵣ)`.
  One of the dimensions of `Mⱼ`, `M'ₖ` may be `0`. The branches are products with a sign `s' = ±s`, and `s' = s` is needed only outside a set `Z₀` which is null in each `Nᵢ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology MeasureTheory Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid Polyfold.SBLocalization Polyfold.Linearization15 Polyfold.StrongBundle
open scoped NNRat

noncomputable section

universe u

namespace SFT

section Small

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} {N : Set X} {F : X → G} {T : P.TangentSpace → G}

/-- A point of the sheet whose image is near that of `x` is near `x`. -/
theorem IsSheetMap.exists_ball {c : P.GraphChart n N} (h : IsSheetMap c F T) {x : X} (hx : x ∈ N) {V : Set X} (hV : V ∈ 𝓝 x) : ∃ ε > 0, ∀ a ∈ N, ‖F a - F x‖ < ε → a ∈ V := by
  obtain ⟨K, hK, h1⟩ := h.anti
  have hxs := c.subset_source hx
  have h2 := c.φ.continuousOn_invFun _ (c.φ.mapsTo_model x hxs)
  have h3 : c.φ.symm ⁻¹' V ∈ 𝓝[c.φ.model.O] (c.φ x) := h2 (by rw [show c.φ.toPartialEquiv.symm (c.φ x) = x from c.φ.symm_apply_apply hxs]; exact hV)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.1 h3
  refine ⟨r / (K + 1), by positivity, fun a ha hF => ?_⟩
  have h4 : ‖c.φ a - c.φ x‖ < r := by
    refine lt_of_le_of_lt (h1 a ha x hx) ?_
    rw [lt_div_iff₀ (by positivity)] at hF
    nlinarith [norm_nonneg (F a - F x)]
  have h5 : c.φ a ∈ c.φ.symm ⁻¹' V := hrV ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact h4, c.φ.mapsTo_model a (c.subset_source ha)⟩
  have h6 : c.φ.symm (c.φ a) ∈ V := h5
  rwa [c.φ.symm_apply_apply (c.subset_source ha)] at h6

/-- The preimage of a Borel set under a map which is continuous on an open set. -/
theorem measurableSet_inter_preimage {Y : Type*} [TopologicalSpace Y] {f : X → Y} {O : Set X} (hO : IsOpen O) (hf : ContinuousOn f O) {K : Set Y} (hK : MeasurableSet[borel Y] K) : MeasurableSet[borel X] (O ∩ f ⁻¹' K) := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  have h1 := (continuousOn_iff_continuous_restrict.1 hf).measurable hK
  have h2 := MeasurableSet.subtype_image hO.measurableSet h1
  convert h2 using 1
  ext x
  exact ⟨fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩, fun ⟨z, hz, hzx⟩ => hzx ▸ ⟨z.2, hz⟩⟩

theorem alt_sum_apply {V r : Type*} [AddCommGroup V] [Module ℝ V] [Fintype r] {m : ℕ} (g : r → V [⋀^Fin m]→ₗ[ℝ] ℝ) (v : Fin m → V) : (∑ i, g i) v = ∑ i, g i v :=
  map_sum (⟨⟨fun a : V [⋀^Fin m]→ₗ[ℝ] ℝ => a v, rfl⟩, fun _ _ => rfl⟩ : (V [⋀^Fin m]→ₗ[ℝ] ℝ) →+ ℝ) g Finset.univ

/-- The integral over a sheet is linear in the form. -/
theorem Sheet.integ_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (S : Sheet E m) {r : Type*} [Fintype r] (b : r → ℝ) (η : r → E → E [⋀^Fin m]→ₗ[ℝ] ℝ) {K : Set E} (h : ∀ i, IntegrableOn (S.dens (η i)) (S.par K)) :
    S.integ (fun y => ∑ i, b i • η i y) K = ∑ i, b i * S.integ (η i) K := by
  unfold Sheet.integ
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (h i).const_mul (b i)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  change S.sgn u * (∑ i, b i • η i (S.φ u)) (S.frame u) = ∑ i, b i * (S.sgn u * η i (S.φ u) (S.frame u))
  rw [alt_sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [AlternatingMap.smul_apply, smul_eq_mul]; ring

end Small

section Wedge

variable {X Y Y' : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {Q' : MPolyfold Y'} {p q : ℕ}

/-- **The wedge product of the pull-backs, read in the product of two charts.** -/
theorem extProd_chartRep {O : Set X} {f₀ : X → Y} {f₁ : X → Y'} (hf₀ : P.IsScSmoothOn Q f₀ O) (hf₁ : P.IsScSmoothOn Q' f₁ O) {ψ : MChart Y} (hψ : Q.IsChart ψ) {ψ' : MChart Y'} (hψ' : Q'.IsChart ψ')
    {α : FormFam Q p} {β : FormFam Q' q} {η : ψ.model.E 0 → (ψ.model.E 0) [⋀^Fin p]→ₗ[ℝ] ℝ} {η' : ψ'.model.E 0 → (ψ'.model.E 0) [⋀^Fin q]→ₗ[ℝ] ℝ} (hη : IsChartRep hψ α η) (hη' : IsChartRep hψ' β η')
    (y : P.Level 1) (hy : P.levelVal 1 y ∈ O) (h₀ : f₀ (P.levelVal 1 y) ∈ ψ.source) (h₁ : f₁ (P.levelVal 1 y) ∈ ψ'.source) (v : Fin (p + q) → P.tangentFiber y) :
    extProd rfl η η' (ψ (f₀ (P.levelVal 1 y)), ψ' (f₁ (P.levelVal 1 y))) (fun i => (chartVec hψ (tangentMapOn hf₀ (v i).1), chartVec hψ' (tangentMapOn hf₁ (v i).1))) = altWedge (pullOn hf₀ α y hy) (pullOn hf₁ β y hy) v := by
  have e0 : ∀ w : Fin p → P.tangentFiber y, η (ψ (f₀ (P.levelVal 1 y))) (fun i => chartVec hψ (tangentMapOn hf₀ (w i).1)) = pullOn hf₀ α y hy w := fun w => by
    refine Eq.trans ?_ (hη (Q.levelMk 1 _ (hf₀.mapsTo_levelSet 1 ⟨hy, levelVal_mem y⟩)) h₀ fun i => tangentMapOnCLM hf₀ hy (levelVal_levelMk _ _ _).symm (w i))
    exact congrArg (η _) (funext fun i => congrArg (chartVec hψ) (tangentMapOnCLM_apply hf₀ hy _ (w i)).symm)
  have e1 : ∀ w : Fin q → P.tangentFiber y, η' (ψ' (f₁ (P.levelVal 1 y))) (fun i => chartVec hψ' (tangentMapOn hf₁ (w i).1)) = pullOn hf₁ β y hy w := fun w => by
    refine Eq.trans ?_ (hη' (Q'.levelMk 1 _ (hf₁.mapsTo_levelSet 1 ⟨hy, levelVal_mem y⟩)) h₁ fun i => tangentMapOnCLM hf₁ hy (levelVal_levelMk _ _ _).symm (w i))
    exact congrArg (η' _) (funext fun i => congrArg (chartVec hψ') (tangentMapOnCLM_apply hf₁ hy _ (w i)).symm)
  unfold extProd
  rw [AlternatingMap.domDomCongr_apply, coe_altWedge, coe_altWedge]
  unfold wedgeFun wedgeFunAux
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ (congrArg₂ (· * ·) ?_ ?_))
  · exact e0 fun i => v (σ (Fin.cast rfl (Fin.castAdd q i)))
  · exact e1 fun i => v (σ (Fin.cast rfl (Fin.natAdd p i)))

end Wedge

variable {A : SEP.{u}} {f : A.Obj → A.W} {Λ : A.W → ℚ≥0} {p q : ℕ} {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

section Split

variable (hf : A.B.IsScFredholmSection f) (Λ) (o o₀ o₁ : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy) {O : Set A.Obj} {f₀ f₁ : A.Obj → A.Obj} (hf₀ : A.X.PObj.IsScSmoothOn A.X.PObj f₀ O) (hf₁ : A.X.PObj.IsScSmoothOn A.X.PObj f₁ O)
  {N : ι → Set A.Obj} (oN : ∀ i, A.X.PObj.SubmanifoldOrientation (N i) (p + q)) (σ : ι → ℚ) {M : κ → Set A.Obj} (oM : ∀ j, A.X.PObj.SubmanifoldOrientation (M j) p) (τ : κ → ℚ)
  {M' : κ' → Set A.Obj} (oM' : ∀ k, A.X.PObj.SubmanifoldOrientation (M' k) q) (ρ : κ' → ℚ) (s : ℚ)

open Classical in
/-- **The weighted oriented branches at `a` are the products of those at `f₀(a)` and `f₁(a)`**, and at the three points they are the weighted oriented tangent spaces of the submanifolds `Nᵢ`, `Mⱼ`, `M'ₖ`. For the `Nᵢ` the boundary orientations of Definition 9.3.8 are used. -/
def SheetSplit (a : A.Obj) : Prop :=
  ∃ (y y₀ y₁ : A.X.PObj.Level 1) (_ : A.X.PObj.levelVal 1 y = a) (hO : A.X.PObj.levelVal 1 y ∈ O) (h₀ : f₀ (A.X.PObj.levelVal 1 y) = A.X.PObj.levelVal 1 y₀) (h₁ : f₁ (A.X.PObj.levelVal 1 y) = A.X.PObj.levelVal 1 y₁)
    (hs : A.X.PObj.levelVal 1 y ∈ A.X.PObj.smoothSet) (hs₀ : A.X.PObj.levelVal 1 y₀ ∈ A.X.PObj.smoothSet) (hs₁ : A.X.PObj.levelVal 1 y₁ ∈ A.X.PObj.smoothSet),
    IsBranchProduct hf Λ (tangentMapOnCLM hf₀ hO h₀ : A.X.PObj.tangentFiber y →ₗ[ℝ] A.X.PObj.tangentFiber y₀) (tangentMapOnCLM hf₁ hO h₁ : A.X.PObj.tangentFiber y →ₗ[ℝ] A.X.PObj.tangentFiber y₁) (o _ hs) (o₀ _ hs₀) (o₁ _ hs₁) s ∧
    (∀ F : A.X.PObj.OrTangent → ℚ, (∑ i, if A.X.PObj.levelVal 1 y ∈ N i then σ i * F ((oN i).tangent (A.X.PObj.levelVal 1 y)) else 0) = (linearization f Λ y).sum fun L q => (q : ℚ) * F (A.X.PObj.boundaryOp (linOr hf hs (o _ hs) L))) ∧
    (∀ F : A.X.PObj.OrTangent → ℚ, (∑ j, if A.X.PObj.levelVal 1 y₀ ∈ M j then τ j * F ((oM j).tangent (A.X.PObj.levelVal 1 y₀)) else 0) = (linearization f Λ y₀).sum fun L q => (q : ℚ) * F (linOr hf hs₀ (o₀ _ hs₀) L)) ∧
    ∀ F : A.X.PObj.OrTangent → ℚ, (∑ k, if A.X.PObj.levelVal 1 y₁ ∈ M' k then ρ k * F ((oM' k).tangent (A.X.PObj.levelVal 1 y₁)) else 0) = (linearization f Λ y₁).sum fun L q => (q : ℚ) * F (linOr hf hs₁ (o₁ _ hs₁) L)

end Split

open Classical in
/-- Sums over sheets are the same for the parts in an open set. -/
theorem sum_restrict {n : ℕ} {N : ι → Set A.Obj} (o : ∀ i, A.X.PObj.SubmanifoldOrientation (N i) n) (σ : ι → ℚ) {V : Set A.Obj} (hV : IsOpen V) {a : A.Obj} (ha : a ∈ V) (F : A.X.PObj.OrTangent → ℚ) :
    (∑ i, @ite ℚ (a ∈ N i ∩ V) (Classical.propDecidable _) (σ i * F (((o i).restrict hV).tangent a)) 0) = ∑ i, if a ∈ N i then σ i * F ((o i).tangent a) else 0 :=
  Finset.sum_congr rfl fun i _ => by
    rw [SubmanifoldOrientation.restrict_tangent _ hV ha]
    by_cases h : a ∈ N i
    · exact (if_pos ⟨h, ha⟩).trans (if_pos h).symm
    · exact (if_neg fun h' => h h'.1).trans (if_neg h).symm

omit [Fintype ι] [Fintype κ] [Fintype κ'] in
theorem tangent_of_inter {M V : Set A.Obj} (hV : IsOpen V) {a : A.Obj} (ha : a ∈ V) {α : A.X.PObj.TangentSpace} (hα : α ∈ A.X.PObj.submanifoldTangent (M ∩ V) a) : α ∈ A.X.PObj.submanifoldTangent M a := by
  rwa [submanifoldTangent_inter_isOpen hV ha] at hα

variable [Nonempty ι]

set_option maxHeartbeats 1600000 in
-- the statement has three families of sheets with their charts
/-- **The product formula for the integrals over the sheets near `x`.** The null set `Z₀` is needed for bad ends and for repeated odd orbits; else it is empty. -/
theorem exists_germ_formula {hf : A.B.IsScFredholmSection f} {o o₀ o₁ : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy} {O : Set A.Obj} {f₀ f₁ : A.Obj → A.Obj} (hf₀ : A.X.PObj.IsScSmoothOn A.X.PObj f₀ O)
    (hf₁ : A.X.PObj.IsScSmoothOn A.X.PObj f₁ O) {x : A.Obj} (hxO : x ∈ O) {x₀ x₁ : A.X.PObj.Level 1} (h₀ : f₀ x = A.X.PObj.levelVal 1 x₀) (h₁ : f₁ x = A.X.PObj.levelVal 1 x₁)
    {N : ι → Set A.Obj} (hN : ∀ i, A.X.PObj.IsSubmanifoldOfDim (N i) (p + q)) (hNm : ∀ i, N i ∈ (A.baseEP.epFormsInftyEval (p + q)).msheets) (oN : ∀ i, A.X.PObj.SubmanifoldOrientation (N i) (p + q)) {σ : ι → ℚ} (hσ : ∀ i, 0 < σ i)
    {M : κ → Set A.Obj} (hM : ∀ j, A.X.PObj.IsSubmanifoldOfDim (M j) p) (hMm : 0 < p → ∀ j, M j ∈ (A.baseEP.epFormsInftyEval p).msheets) (oM : ∀ j, A.X.PObj.SubmanifoldOrientation (M j) p) {τ : κ → ℚ} (hτ : ∀ j, 0 < τ j)
    {M' : κ' → Set A.Obj} (hM' : ∀ k, A.X.PObj.IsSubmanifoldOfDim (M' k) q) (hMm' : 0 < q → ∀ k, M' k ∈ (A.baseEP.epFormsInftyEval q).msheets) (oM' : ∀ k, A.X.PObj.SubmanifoldOrientation (M' k) q) {ρ : κ' → ℚ} (hρ : ∀ k, 0 < ρ k)
    (hx : ∀ i, x ∈ N i) (hxM : ∀ j, A.X.PObj.levelVal 1 x₀ ∈ M j) (hxM' : ∀ k, A.X.PObj.levelVal 1 x₁ ∈ M' k)
    (hred : ∀ i, ∀ α ∈ A.X.PObj.submanifoldTangent (N i) x, A.X.PObj.IsReducedVec x α) (hredM : ∀ j, ∀ α ∈ A.X.PObj.submanifoldTangent (M j) (A.X.PObj.levelVal 1 x₀), A.X.PObj.IsReducedVec (A.X.PObj.levelVal 1 x₀) α)
    (hredM' : ∀ k, ∀ α ∈ A.X.PObj.submanifoldTangent (M' k) (A.X.PObj.levelVal 1 x₁), A.X.PObj.IsReducedVec (A.X.PObj.levelVal 1 x₁) α)
    (hinjT : ∀ i, ∀ α ∈ A.X.PObj.submanifoldTangent (N i) x, ∀ β ∈ A.X.PObj.submanifoldTangent (N i) x, tangentMapOn hf₀ α = tangentMapOn hf₀ β → tangentMapOn hf₁ α = tangentMapOn hf₁ β → α = β)
    (hinj : ∃ O' ∈ 𝓝 x, InjOn (fun a => (f₀ a, f₁ a)) (O' ∩ ⋃ i, N i)) (hpq : 0 < p + q) {s : ℚ} (hs : (s : ℝ) = 1 ∨ (s : ℝ) = -1)
    {Z₀ : Set A.Obj} (hZ₀ : ∃ D ∈ 𝓝 x, ∀ i, ∀ V : Set A.Obj, IsOpen V → V ⊆ D → ∀ c : A.X.PObj.GraphChart (p + q) (N i ∩ V), volume {t ∈ c.dom | c.q t ∈ Z₀} = 0)
    (hsplit : ∀ᶠ a in 𝓝 x, a ∈ ⋃ i, N i → ∃ s' : ℚ, (s' = s ∨ s' = -s) ∧ (a ∉ Z₀ → s' = s) ∧ SheetSplit Λ hf o o₀ o₁ hf₀ hf₁ oN σ oM τ oM' ρ s' a) {O₃ : Set A.Obj} (hO₃ : O₃ ∈ 𝓝 x) :
    ∃ (V : Set A.Obj) (hVO : V ⊆ O), V ⊆ O₃ ∧ IsOpen V ∧ x ∈ V ∧
      (∀ V' ∈ 𝓝 x, ∃ B₀ ∈ 𝓝 (A.X.PObj.levelVal 1 x₀), ∃ B₁ ∈ 𝓝 (A.X.PObj.levelVal 1 x₁), ∀ i, ∀ a ∈ N i ∩ V, f₀ a ∈ B₀ → f₁ a ∈ B₁ → a ∈ V') ∧
      ∃ V₀ ∈ 𝓝 (A.X.PObj.levelVal 1 x₀), ∃ V₁ ∈ 𝓝 (A.X.PObj.levelVal 1 x₁), ∀ K₀ ⊆ V₀, ∀ K₁ ⊆ V₁, MeasurableSet[borel A.Obj] K₀ → MeasurableSet[borel A.Obj] K₁ →
        MeasurableSet[borel A.Obj] {a ∈ V | f₀ a ∈ K₀ ∧ f₁ a ∈ K₁} ∧
        ∀ (r : Type) [Fintype r] (b : r → ℝ) (α : r → A.baseEP.X.epForms p) (β : r → A.baseEP.X.epForms q) (ω : A.baseEP.X.epForms (p + q)),
          (∀ i, ∀ y : A.X.PObj.Level 1, A.X.PObj.levelVal 1 y ∈ N i → ∀ hy : A.X.PObj.levelVal 1 y ∈ V, ∀ v : Fin (p + q) → A.X.PObj.tangentFiber y, (∀ l, (v l).1 ∈ A.X.PObj.submanifoldTangent (N i) (A.X.PObj.levelVal 1 y)) →
            ω.1 y v = ∑ l, b l * altWedge (pullOn hf₀ (α l).1 y (hVO hy)) (pullOn hf₁ (β l).1 y (hVO hy)) v) →
          ∑ i, (σ i : ℝ) * (A.baseEP.epFormsInftyEval (p + q)).msInteg (A.baseEP.epFormsInftyOf (p + q) 0 ω) (N i) (oN i).tangent {a ∈ N i | a ∈ V ∧ f₀ a ∈ K₀ ∧ f₁ a ∈ K₁} =
            (s : ℝ) * ∑ l, b l * ((∑ j, (τ j : ℝ) * partInteg (A := A.baseEP) (M j) (oM j) (α l) x₀ K₀) * ∑ k, (ρ k : ℝ) * partInteg (A := A.baseEP) (M' k) (oM' k) (β l) x₁ K₁) := by
  classical
  obtain ⟨ψ, hψ, hxψ⟩ := A.X.PObj.exists_isChart_mem_source (A.X.PObj.levelVal 1 x₀)
  obtain ⟨ψ', hψ', hxψ'⟩ := A.X.PObj.exists_isChart_mem_source (A.X.PObj.levelVal 1 x₁)
  let _ : MeasurableSpace (ψ.model.E 0) := borel _
  have _ : BorelSpace (ψ.model.E 0) := ⟨rfl⟩
  let _ : MeasurableSpace (ψ'.model.E 0) := borel _
  have _ : BorelSpace (ψ'.model.E 0) := ⟨rfl⟩
  obtain ⟨V₀, hV₀, c₀, k₀, hxV₀, hVψ, key₀⟩ := exists_floor_chart (A := A.baseEP) hM hMm oM hxM hψ hxψ
  obtain ⟨V₁, hV₁, c₁, k₁, hxV₁, hVψ', key₁⟩ := exists_floor_chart (A := A.baseEP) hM' hMm' oM' hxM' hψ' hxψ'
  obtain ⟨O₁, hO₁, hO₁o, hxO₁⟩ := _root_.mem_nhds_iff.1 hsplit
  obtain ⟨O₂', hO₂', hinj⟩ := hinj
  have hsR := hs
  obtain ⟨D₀, hD₀, hnull⟩ := hZ₀
  obtain ⟨O₂, hO₂, hO₂o, hxO₂⟩ := _root_.mem_nhds_iff.1 (inter_mem hO₂' (inter_mem hO₃ hD₀))
  choose Z hZ hxZ hZs using fun i => (A.baseEP.epFormsInftyEval (p + q)).exists_mem_sheets (hN i) (hx i)
  let U : Set A.Obj := ((O ∩ f₀ ⁻¹' V₀) ∩ (O ∩ f₁ ⁻¹' V₁)) ∩ (O₁ ∩ O₂) ∩ ⋂ i, Z i
  have hU : IsOpen U := (((hf₀.continuousOn.isOpen_inter_preimage hf₀.isOpen hV₀).inter (hf₁.continuousOn.isOpen_inter_preimage hf₁.isOpen hV₁)).inter (hO₁o.inter hO₂o)).inter (isOpen_iInter_of_finite hZ)
  have hxU : x ∈ U := ⟨⟨⟨⟨hxO, show f₀ x ∈ V₀ from h₀ ▸ hxV₀⟩, hxO, show f₁ x ∈ V₁ from h₁ ▸ hxV₁⟩, hxO₁, hxO₂⟩, mem_iInter.2 hxZ⟩
  let T : A.X.PObj.TangentSpace → ψ.model.E 0 × ψ'.model.E 0 := fun α => (chartVec hψ (tangentMapOn hf₀ α), chartVec hψ' (tangentMapOn hf₁ α))
  have hsm : ∀ i, x ∈ N i → ∀ a ∈ N i ∩ U, StrictAlong A.X.PObj (N i) (fun a => (ψ (f₀ a), ψ' (f₁ a))) T a := fun i _ a ha =>
    (strictAlong_of_isScSmoothOn (hN i).1 hf₀ ha.1 ha.2.1.1.1.1 hψ (hVψ ha.2.1.1.1.2)).prodMk (strictAlong_of_isScSmoothOn (hN i).1 hf₁ ha.1 ha.2.1.1.1.1 hψ' (hVψ' ha.2.1.1.2.2))
  have hct : ∀ i, x ∈ N i → ContAlong A.X.PObj (N i) T x := fun i hi =>
    (contAlong_of_isScSmoothOn (hN i).1 hf₀ hi hxO hψ (h₀ ▸ hxψ)).prodMk (contAlong_of_isScSmoothOn (hN i).1 hf₁ hi hxO hψ' (h₁ ▸ hxψ'))
  obtain ⟨V, hV, hxV, hVU, hc⟩ := exists_isSheetMap_family hN hU hxU hsm hct fun i hi α hα β hβ hab => by
    have hlv : ∀ α ∈ A.X.PObj.submanifoldTangent (N i) x, α ∈ A.X.PObj.tangentPreimage O := fun α hα => by change _ ∈ O; rw [hα.1]; exact hxO
    have e1 : chartVec hψ (tangentMapOn hf₀ α) = chartVec hψ (tangentMapOn hf₀ β) := (Prod.mk.inj hab).1
    have e2 : chartVec hψ' (tangentMapOn hf₁ α) = chartVec hψ' (tangentMapOn hf₁ β) := (Prod.mk.inj hab).2
    refine hinjT i α hα β hβ ?_ ?_
    · exact chartVec_injOn hψ (h₀ ▸ hxψ : f₀ x ∈ ψ.source) ((levelVal_tangentProj_tangentMapOn hf₀ (hlv α hα)).trans (congrArg f₀ hα.1)) ((levelVal_tangentProj_tangentMapOn hf₀ (hlv β hβ)).trans (congrArg f₀ hβ.1)) e1
    · exact chartVec_injOn hψ' (h₁ ▸ hxψ' : f₁ x ∈ ψ'.source) ((levelVal_tangentProj_tangentMapOn hf₁ (hlv α hα)).trans (congrArg f₁ hα.1)) ((levelVal_tangentProj_tangentMapOn hf₁ (hlv β hβ)).trans (congrArg f₁ hβ.1)) e2
  choose c k using fun i => hc i (hx i)
  have hVO : V ⊆ O := fun a ha => (hVU ha).1.1.1.1
  have hVV₀ : ∀ a ∈ V, f₀ a ∈ V₀ := fun a ha => (hVU ha).1.1.1.2
  have hVV₁ : ∀ a ∈ V, f₁ a ∈ V₁ := fun a ha => (hVU ha).1.1.2.2
  have hσ' : ∀ i, (0 : ℝ) < σ i := fun i => Rat.cast_pos.2 (hσ i)
  have hτ' : ∀ i, (0 : ℝ) < τ i := fun i => Rat.cast_pos.2 (hτ i)
  have hρ' : ∀ i, (0 : ℝ) < ρ i := fun i => Rat.cast_pos.2 (hρ i)
  -- the formula for the image sheets
  obtain ⟨W, hW, W', hW', key⟩ := exists_local_product_of_null (P := A.X.PObj) (Q := A.X.PObj) (Q' := A.X.PObj) (f := f₀) (f' := f₁) (N := fun i => N i ∩ V) (M := fun j => M j ∩ V₀) (M' := fun j => M' j ∩ V₁) (x := x) (T := T) k (fun i => (oN i).restrict hV) hσ'
    k₀ (fun j => (oM j).restrict hV₀) hτ' k₁ (fun j => (oM' j).restrict hV₁) hρ' (fun i => ⟨hx i, hxV⟩) (fun j => ⟨h₀ ▸ hxM j, hVV₀ x hxV⟩) (fun j => ⟨h₁ ▸ hxM' j, hVV₁ x hxV⟩) (fun i => (hct i (hx i)).inter_isOpen hV hxV)
    (fun j => contAlong_chart (k₀ j).dim.1 ⟨h₀ ▸ hxM j, hVV₀ x hxV⟩ hψ (h₀ ▸ hxψ)) (fun j => contAlong_chart (k₁ j).dim.1 ⟨h₁ ▸ hxM' j, hVV₁ x hxV⟩ hψ' (h₁ ▸ hxψ'))
    (fun i α hα => hred i α (tangent_of_inter hV hxV hα)) (fun j α hα => by rw [h₀] at hα ⊢; exact hredM j α (tangent_of_inter hV₀ hxV₀ hα)) (fun j α hα => by rw [h₁] at hα ⊢; exact hredM' j α (tangent_of_inter hV₁ hxV₁ hα))
    ψ.toPartialEquiv.injOn (fun j => inter_subset_right.trans hVψ) (fun i a ha => hVψ (hVV₀ a ha.2)) ψ'.toPartialEquiv.injOn (fun j => inter_subset_right.trans hVψ') (fun i a ha => hVψ' (hVV₁ a ha.2))
    (fun a ha a' ha' he => by
      obtain ⟨i, hi, hiV⟩ := mem_iUnion.1 ha
      obtain ⟨i', hi', hiV'⟩ := mem_iUnion.1 ha'
      refine hinj ⟨(hO₂ (hVU hiV).1.2.2).1, mem_iUnion.2 ⟨i, hi⟩⟩ ⟨(hO₂ (hVU hiV').1.2.2).1, mem_iUnion.2 ⟨i', hi'⟩⟩ (Prod.ext ?_ ?_)
      · exact ψ.toPartialEquiv.injOn (hVψ (hVV₀ a hiV)) (hVψ (hVV₀ a' hiV')) (Prod.mk.inj he).1
      · exact ψ'.toPartialEquiv.injOn (hVψ' (hVV₁ a hiV)) (hVψ' (hVV₁ a' hiV')) (Prod.mk.inj he).2)
    hs (fun i => hnull i V hV (fun a ha => (hO₂ (hVU ha).1.2.2).2.2) (c i)) (fun a ha => by
      obtain ⟨i, hi, hiV⟩ := mem_iUnion.1 ha
      obtain ⟨s', hss, hsZ, y, y₀, y₁, rfl, hO, e₀, e₁, hs, hs₀, hs₁, hB, sN, sM, sM'⟩ := hO₁ (hVU hiV).1.2.1 (mem_iUnion.2 ⟨i, hi⟩)
      have hs' : (s' : ℝ) = 1 ∨ (s' : ℝ) = -1 := by
        rcases hss with rfl | rfl
        · exact hsR
        · rcases hsR with h | h <;> [right; left] <;> push_cast <;> rw [h] <;> simp
      refine ⟨s', hs', fun h => congrArg _ (hsZ h), fun S => ?_⟩
      exact sum_frames_eq_prod (p := p) (q := q) hs' hB e₀ e₁ (fun α => Prod.ext (congrArg (chartVec hψ) (tangentMapOnCLM_apply hf₀ hO e₀ α).symm) (congrArg (chartVec hψ') (tangentMapOnCLM_apply hf₁ hO e₁ α).symm)) k (fun i => (oN i).restrict hV)
        k₀ (fun j => (oM j).restrict hV₀) k₁ (fun j => (oM' j).restrict hV₁) (fun F => (sum_restrict oN σ hV hiV F).trans (sN F)) (fun F => (sum_restrict oM τ hV₀ (e₀ ▸ hVV₀ _ hiV) F).trans (sM F)) (fun F => (sum_restrict oM' ρ hV₁ (e₁ ▸ hVV₁ _ hiV) F).trans (sM' F)) S)
  refine ⟨V, hVO, fun a ha => (hO₂ (hVU ha).1.2.2).2.1, hV, hxV, fun V' hV' => ?_, ?_⟩
  · choose ε hε h2 using fun i => (k i).exists_ball ⟨hx i, hxV⟩ hV'
    have hB : ∀ (φ : MChart A.Obj) (z : A.Obj), z ∈ φ.source → {a | ∀ i, ‖φ a - φ z‖ < ε i} ∈ 𝓝 z := fun φ z hz => by
      have h3 : ContinuousAt (fun a => ‖φ a - φ z‖) z := (((φ.continuousOn_toFun z hz).continuousAt (φ.isOpen_source.mem_nhds hz)).sub continuousAt_const).norm
      exact eventually_all.2 fun i => h3.eventually_lt_const (by simpa using hε i)
    refine ⟨_, hB ψ _ hxψ, _, hB ψ' _ hxψ', fun i a ha ha₀ ha₁ => h2 i a ha ?_⟩
    rw [← h₀] at ha₀
    rw [← h₁] at ha₁
    exact max_lt (ha₀ i) (ha₁ i)
  have hnb : ∀ (φ : MChart A.Obj) {z : A.Obj} (_ : z ∈ φ.source) {W : Set (φ.model.E 0)}, W ∈ 𝓝 (φ z) → φ ⁻¹' interior W ∈ 𝓝 z := fun φ z hz W hW => ((φ.continuousOn_toFun z hz).continuousAt (φ.isOpen_source.mem_nhds hz)) (interior_mem_nhds.2 hW)
  rw [h₀] at hW
  rw [h₁] at hW'
  refine ⟨V₀ ∩ ψ ⁻¹' interior W, inter_mem (hV₀.mem_nhds hxV₀) (hnb ψ hxψ hW), V₁ ∩ ψ' ⁻¹' interior W', inter_mem (hV₁.mem_nhds hxV₁) (hnb ψ' hxψ' hW'), fun K₀ hK₀ K₁ hK₁ mK₀ mK₁ => ?_⟩
  have mS : MeasurableSet[borel A.Obj] {a ∈ V | f₀ a ∈ K₀ ∧ f₁ a ∈ K₁} := by
    have h3 := @MeasurableSet.inter _ (borel A.Obj) _ _ (measurableSet_inter_preimage hV (hf₀.continuousOn.mono hVO) mK₀) (measurableSet_inter_preimage hV (hf₁.continuousOn.mono hVO) mK₁)
    convert h3 using 1
    ext a
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
  refine ⟨mS, fun r _ b α β ω hω => ?_⟩
  obtain ⟨B₀, mB₀, eB₀⟩ := exists_measurable_chart ψ mK₀ fun a ha => hVψ (hK₀ ha).1
  obtain ⟨B₁, mB₁, eB₁⟩ := exists_measurable_chart ψ' mK₁ fun a ha => hVψ' (hK₁ ha).1
  have eB₀' : K₀ = ψ.source ∩ ψ ⁻¹' (B₀ ∩ interior W) := ext fun a => ⟨fun ha => ⟨(eB₀.subset ha).1, (eB₀.subset ha).2, (hK₀ ha).2⟩, fun ha => eB₀.superset ⟨ha.1, ha.2.1⟩⟩
  have eB₁' : K₁ = ψ'.source ∩ ψ' ⁻¹' (B₁ ∩ interior W') := ext fun a => ⟨fun ha => ⟨(eB₁.subset ha).1, (eB₁.subset ha).2, (hK₁ ha).2⟩, fun ha => eB₁.superset ⟨ha.1, ha.2.1⟩⟩
  choose η hη using fun l => exists_chartRep hψ (α l).1
  choose η' hη' using fun l => exists_chartRep hψ' (β l).1
  have key' := fun l => key (η l) (η' l) (inter_subset_right.trans interior_subset : B₀ ∩ interior W ⊆ W) (inter_subset_right.trans interior_subset : B₁ ∩ interior W' ⊆ W') (mB₀.inter isOpen_interior.measurableSet) (mB₁.inter isOpen_interior.measurableSet)
    (fun j => (key₀ (α l) (η l) (hη l)).1 j _) fun j => (key₁ (β l) (η' l) (hη' l)).1 j _
  -- the integrals over the sheets of the face
  have hface : ∀ i, (A.baseEP.epFormsInftyEval (p + q)).msInteg (A.baseEP.epFormsInftyOf (p + q) 0 ω) (N i) (oN i).tangent {a ∈ N i | a ∈ V ∧ f₀ a ∈ K₀ ∧ f₁ a ∈ K₁} =
      ∑ l, b l * ((k i).imageSheet ((oN i).restrict hV).tangent).integ (extProd rfl (η l) (η' l)) ((B₀ ∩ interior W) ×ˢ (B₁ ∩ interior W')) := fun i => by
    have hsh : N i ∩ V ∈ (A.baseEP.epFormsInftyEval (p + q)).sheets := by
      have h3 := FormEval.inter_mem_sheets (hZs i) hV
      rwa [inter_assoc, inter_eq_right.2 fun a ha => mem_iInter.1 (hVU ha).2 i] at h3
    rw [← Sheet.integ_sum _ _ _ fun l => (key' l).1 i]
    refine (msInteg_eq_integ_chart (X := A.baseEP.X) hpq (hNm i) (oN i) hV (k i) hsh (η := fun z => ∑ l, b l • extProd rfl (η l) (η' l) z) (fun a ha => ?_) (fun a ha => ⟨ha.1, ha.2.1⟩) ?_).trans (Sheet.integ_congr_set _ _ fun z hz => ?_)
    · obtain ⟨y, w, rfl, hw⟩ := exists_level_frame (A := A.baseEP) (k i).dim.1 ha fun l => (c i).tvec_mem ha l
      have h2 : (c i).tvec (A.X.PObj.levelVal 1 y) = fun l => (w l).1 := funext fun l => (hw l).symm
      have h3 : ∀ l, (w l).1 ∈ A.X.PObj.submanifoldTangent (N i ∩ V) (A.X.PObj.levelVal 1 y) := fun l => by rw [hw l]; exact (c i).tvec_mem ha l
      rw [h2]
      refine (ev_epFormsInftyOf (A := A.baseEP) hpq ω (k i).dim.1 y ha w h3).trans ((hω i y ha.1 ha.2 w fun l => tangent_of_inter hV ha.2 (h3 l)).trans ?_)
      rw [alt_sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [AlternatingMap.smul_apply, smul_eq_mul]
      exact congrArg _ (extProd_chartRep hf₀ hf₁ hψ hψ' (hη l) (hη' l) y (hVO ha.2) (hVψ (hVV₀ _ ha.2)) (hVψ' (hVV₁ _ ha.2)) w).symm
    · have h3 : {a ∈ N i | a ∈ V ∧ f₀ a ∈ K₀ ∧ f₁ a ∈ K₁} = {a ∈ V | f₀ a ∈ K₀ ∧ f₁ a ∈ K₁} ∩ N i := inter_comm _ _
      rw [h3]
      exact SheetNullSets.isMeasIn_inter_iff.2 (SheetNullSets.isMeasIn_of_borel mS)
    · rw [(k i).carrier_imageSheet] at hz
      obtain ⟨a, ha, rfl⟩ := hz
      constructor
      · rintro ⟨a', ⟨ha1, ha2, ha3, ha4⟩, he⟩
        rw [← he]
        exact ⟨(eB₀'.subset ha3).2, (eB₁'.subset ha4).2⟩
      · rintro ⟨h3, h4⟩
        exact ⟨a, ⟨ha.1, ha.2, eB₀'.superset ⟨hVψ (hVV₀ a ha.2), h3⟩, eB₁'.superset ⟨hVψ' (hVV₁ a ha.2), h4⟩⟩, rfl⟩
  simp only [hface]
  rw [Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h5 := (key' l).2
  have h6 : ∀ j, partInteg (A := A.baseEP) (M j) (oM j) (α l) x₀ K₀ = ((k₀ j).imageSheet ((oM j).restrict hV₀).tangent).integ (η l) (B₀ ∩ interior W) := fun j => (key₀ (α l) (η l) (hη l)).2 j K₀ _ mK₀ (fun a ha => (hK₀ ha).1) eB₀'
  have h7 : ∀ j, partInteg (A := A.baseEP) (M' j) (oM' j) (β l) x₁ K₁ = ((k₁ j).imageSheet ((oM' j).restrict hV₁).tangent).integ (η' l) (B₁ ∩ interior W') := fun j => (key₁ (β l) (η' l) (hη' l)).2 j K₁ _ mK₁ (fun a ha => (hK₁ ha).1) eB₁'
  simp only [h6, h7]
  rw [show ∀ u v : ℝ, (s : ℝ) * (b l * (u * v)) = b l * (s * (u * v)) from fun u v => by ring, ← h5, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end SFT
