import SFT.Building.BundlePolyfold

/-!
# The Cauchy–Riemann section of the strong bundle `ℰ_J → 𝒮`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 and Theorem 1.11;
blueprint for the stable buildings, 15.1 and 15.2.

* **`Building.IsHolomorphic`**: `T ũ ∘ j = J̃ ∘ T ũ` at the points which are not punctures or nodal points; **`Building.crSection_eq_zero_iff`**: this is `½ (T ũ + J̃ T ũ j) = 0`.
  `Building.Iso.isHolomorphic_iff`: it depends on the isomorphism class only; `Building.isHolomorphic_change`: also not on the shifts of the floors.
* `CRChart.obj_sec`: in the charts `K → O` the family `α ↦ ½ (T ũ + J̃ T ũ j)` is the sc-smooth section of `CRData`.
* **`existsUnique_dbarJ`** (15.1, 15.2): there is exactly one sc-smooth section `f` of the strong polyfold bundle `|ℰ_J| → |𝒮|` with `f([α]) = [α, ½ (T ũ + J̃ T ũ j)]` for all stable buildings `α`. The
  right side is independent of the representative `α`.
* **`dbarJ`**, `dbarJ_apply`, **`mem_solutionSet_dbarJ`**: this section `∂̄_J̃`, and its zero set, the set of the classes of the holomorphic buildings.
* **`exists_dbar_buildings`**: the same for the polyfold of all full charts, with all the hypotheses stated.

The theorems have the hypothesis `FibreTransitions` of `BundlePolyfold.lean` and polyfold data `𝒬`. These are proved in `BundleTransitionFibres.lean` (`ChartData.FormData.hasFibreMaps`) and
`TransitionMember.lean` (`buildings_polyfoldData`); the result without hypotheses is `dbar_theorem` in `BuildingTheorem.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

/-! ## 1. Holomorphic buildings -/

namespace Building

variable {α α' : Building H 3 (δ.δ 0).δ}

/-- **The building is `J̃`-holomorphic**: `T ũ (j v) = J̃ (T ũ v)` at the points which are not punctures or nodal points. -/
def IsHolomorphic (α : Building H 3 (δ.δ 0).δ) : Prop :=
  ∀ x ∉ α.data.punct, x ∉ α.dom.nodalPts → ∀ v, α.dom.tmap α.data.a α.data.u x (α.dom.j.J x v) = J.Jtilde (α.data.u x) (α.dom.tmap α.data.a α.data.u x v)

/-- **The zeros of the Cauchy–Riemann form are the holomorphic buildings.** -/
theorem crSection_eq_zero_iff : α.crSection δ = 0 ↔ α.IsHolomorphic := by
  have key : ∀ (q : Q) (a b : ℝ × E), (1 / 2 : ℝ) • (a + J.Jtilde q b) = 0 ↔ b = J.Jtilde q a := fun q a b => by
    rw [smul_eq_zero_iff_right (by norm_num)]
    have h1 : ∀ v, J.Jtilde q (J.Jtilde q v) = -v := J.toCylJ.sq q
    constructor
    · intro h
      rw [eq_neg_of_add_eq_zero_left h, map_neg, h1, neg_neg]
    · rintro rfl
      rw [h1, add_neg_cancel]
  constructor
  · intro h x h1 h2 v
    have h3 := α.crSection_apply (d := δ) h1 h2 v
    rw [h] at h3
    exact (key _ _ _).1 h3.symm
  · intro h
    funext x
    by_cases hx : x ∈ (α.ends δ).pts
    · exact crForm_of_mem hx
    · have h1 := not_or.1 fun h => hx (mem_pts_ends.2 h)
      refine ContinuousLinearMap.ext fun v => ?_
      exact (α.crSection_apply (d := δ) h1.1 h1.2 v).trans ((key _ _ _).2 (h x h1.1 h1.2 v))

/-- Being holomorphic depends on the isomorphism class only. -/
theorem Iso.isHolomorphic_iff [HasProperEmbedding E Q] (f : α.Iso α') : α.IsHolomorphic ↔ α'.IsHolomorphic := by
  rw [← crSection_eq_zero_iff, ← crSection_eq_zero_iff]
  have h := congrArg Subtype.val (act_crSection (d := δ) f)
  have h1 : (⟨α.crSection δ, α.crSection_mem⟩ : α.mu δ 0) = 0 ↔ (⟨α'.crSection δ, α'.crSection_mem⟩ : α'.mu δ 0) = 0 := by
    rw [← act_crSection f]; exact (LinearEquiv.map_eq_zero_iff _).symm
  exact ⟨fun h => congrArg Subtype.val (h1.1 (Subtype.ext h)), fun h => congrArg Subtype.val (h1.2 (Subtype.ext h))⟩

/-- Being holomorphic does not depend on the shifts of the floors, nor on the values at the punctures. -/
theorem isHolomorphic_change (hδ : ∀ o, 0 ≤ (δ.δ 0).δ o) (a' : α.dom.S → ℝ) (u' : α.dom.S → Q) (c : ℕ → ℝ) (ha : ∀ x, x ∉ α.data.punct → a' x = α.data.a x + c (α.data.floor x))
    (hu : ∀ x, x ∉ α.data.punct → u' x = α.data.u x) : (α.change hδ a' u' c ha hu).IsHolomorphic ↔ α.IsHolomorphic := by
  rw [← crSection_eq_zero_iff, ← crSection_eq_zero_iff, crSection_change]
  rfl

end Building

/-! ## 2. The section in the charts -/

section Section

variable [HasProperEmbedding E Q] (𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞))

/-- **In the charts the family `α ↦ ½ (T ũ + J̃ T ũ j)` is the section of `CRData`.** -/
theorem CRChart.obj_sec (i : CRChart δ 𝒞) (x : i.X.Space) :
    (i.bundleChart 𝒬).obj (show (i.bundleChart 𝒬).K from i.D.sec x) = (formsFunctor δ).objMk (ChartData.obj x) (crFamily δ (ChartData.obj x)) := by
  refine Sigma.ext rfl (heq_of_eq (ULift.ext _ _ ?_))
  exact (i.D.formsCLE_down _ _).trans (Subtype.ext (i.D.toForms_sec x))

/-! ## 3. The section of the strong polyfold bundle -/

variable [CompactSpace Q] (h𝒞 : HoldsForSmall 𝒞) (H₃ : FibreTransitions δ 𝒞)

/-- **The Cauchy–Riemann section** (Theorem 11.3 of the Lectures, without the Fredholm property): there is exactly one sc-smooth section `f` of `|ℰ_J| → |𝒮|` with `f([α]) = [α, ½ (T ũ + J̃ T ũ j)]`. So the class on the
right side does not depend on the representative, and it is sc-smooth in the sense of polyfolds. -/
theorem existsUnique_dbarJ : ∃! f : StrongPolyfoldBundle.ScSection (crBundle 𝒬 h𝒞 H₃),
    ∀ a : (buildings δ).Obj, f.toFun (𝒬.gct.toGroupoidStr.π a) = (formsFunctor δ).groupoid.π ((formsFunctor δ).objMk a (crFamily δ a)) :=
  existsUnique_scSection (C := 𝒬.gct) (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) _ _ _ _ _ (σ := crFamily δ) crFamily_natural (s := fun i => i.D.sec) (fun i => i.D.isScSmoothSection_sec)
    fun i x => i.obj_sec 𝒬 x

/-- **The section `∂̄_J̃`** of the strong polyfold bundle `|ℰ_J| → |𝒮|`. -/
def dbarJ : StrongPolyfoldBundle.ScSection (crBundle 𝒬 h𝒞 H₃) :=
  naturalSection (C := 𝒬.gct) (fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) _ _ _ _ _ (σ := crFamily δ) crFamily_natural (s := fun i => i.D.sec) (fun i => i.D.isScSmoothSection_sec)
    fun i x => i.obj_sec 𝒬 x

theorem dbarJ_apply (a : (buildings δ).Obj) : (dbarJ 𝒬 h𝒞 H₃).toFun (𝒬.gct.toGroupoidStr.π a) = (formsFunctor δ).groupoid.π ((formsFunctor δ).objMk a (crFamily δ a)) :=
  naturalSection_apply (C := 𝒬.gct) (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) _ _ _ _ _ _ _ _ a

/-- **The zero set of `∂̄_J̃` is the set of the classes of the holomorphic buildings.** -/
theorem mem_solutionSet_dbarJ (a : (buildings δ).Obj) : (buildings δ).π a ∈ (dbarJ 𝒬 h𝒞 H₃).solutionSet ↔ a.1.IsHolomorphic :=
  (mem_solutionSet_naturalSection (C := 𝒬.gct) (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) _ _ _ _ _ _ _ _ a).trans ((crFamily_eq_zero_iff a).trans Building.crSection_eq_zero_iff)

end Section

/-! ## 4. The case of all full charts -/

/-- **The polyfold of stable buildings over a closed manifold with its strong bundle and the Cauchy–Riemann section**, from the three statements on the transitions between charts: the existence of the
families of 12.1 (`HasTransition`), the condition on unglued buildings (`HasNearbyUnglued`), and the sc-smoothness of the transitions on the fibres (`HasFibreMaps`). There are polyfold data `𝒬` for all
full charts, a strong polyfold bundle `|ℰ_J| → |𝒮|` over the polyfold structure given by `𝒬`, with metrizable total space, and an sc-smooth section `f` of it with
`f([α]) = [α, ½ (T ũ + J̃ T ũ j)]`, whose zeros are the classes of the holomorphic buildings. -/
theorem exists_dbar_buildings [CompactSpace Q]
    (H₁ : ∀ (X X' : ChartData δ), X.IsFull → X'.IsFull → ∀ (p₀ : X.Sp 0) (p₀' : X'.Sp 0) (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (X.glued p₀ hp) (X'.glued p₀' hp')),
      ChartData.HasTransition hp hp' Φ₀)
    (H₂ : ∀ X : ChartData δ, X.IsFull → X.HasNearbyUnglued)
    (H₃ : ∀ (X X' : ChartData δ) (D : X.FormData) (D' : X'.FormData), X.IsFull → X'.IsFull → D.HasFibreMaps D') :
    ∃ (𝒬 : PolyfoldData (buildingUniformizers δ fun _ => True) (buildingCS δ fun _ => True)) (H : FibreTransitions δ fun _ => True),
      @TopologicalSpace.MetrizableSpace _ (bundleTop 𝒬) ∧
      (crBundle 𝒬 holdsForSmall_true H).polyfold = 𝒬.construction.polyfoldClass 𝒬.isZhou_isEffective.2.1 ∧
      ∃ f : StrongPolyfoldBundle.ScSection (crBundle 𝒬 holdsForSmall_true H),
        (∀ a : (buildings δ).Obj, f.toFun (𝒬.gct.toGroupoidStr.π a) = (formsFunctor δ).groupoid.π ((formsFunctor δ).objMk a (crFamily δ a))) ∧
        ∀ a : (buildings δ).Obj, 𝒬.gct.toGroupoidStr.π a ∈ f.solutionSet ↔ a.1.IsHolomorphic := by
  have 𝒬 := polyfoldData_full H₁ H₂
  have H : FibreTransitions δ fun _ => True := fibreTransitions_of H₃
  exact ⟨𝒬, H, metrizable_bundleTop 𝒬 holdsForSmall_true H, polyfold_crBundle 𝒬 holdsForSmall_true H, dbarJ 𝒬 holdsForSmall_true H, dbarJ_apply 𝒬 holdsForSmall_true H,
    mem_solutionSet_dbarJ 𝒬 holdsForSmall_true H⟩

end SFT
