import SFT.Building.PreUniformizer
import SFT.Building.BundleChart
import SFT.Building.MapRegular
import GWMemoir.GwIsoBunGen

/-!
# The strong bundle over a uniformizer of the category of stable buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11 and 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6; blueprint for the
stable buildings, 14.5, 15.1 and 15.2.

Let `X` be the data for a chart at a building, `O` its parameter space, `G` the group of the automorphisms of the building, and `Ψ : G ⋉ O → C`, `p ↦ Ψ(p)`, the uniformizer of `PreUniformizer.lean`.

* `FormData.Total`, `proj`, **`FormData.bundle`**: the strong bundle `K → O`, `K = {(p, ξ) | ρ_{a(p)} ξ = ξ, Pr(w_p) ξ = ξ}`.
* **`FormData.isStrongBundleMap_smul`**: `f ∗ (p, ξ) = (f ∗ p, ξ ∘ Tf⁻¹)` is an action of `G` by strong bundle maps over the action on `O`.
* **`FormData.bundleData`**: these are the data of a strong bundle uniformizer over `Ψ`, in the form used for the bundles over a category (`GwIsoBunData`).
* **`FormData.toForms`**: the bijection `Ψ̄(p, ·)` from the fibre of `K` over `p` to the space `μ(Ψ(p))` of the `(0,1)`-forms along `Ψ(p)`; **`toForms_smul`**: it carries the action of `f` to the
  action of the morphism `Ψ(p) → Ψ(f ∗ p)`; `mem_oneSet_iff`: the points of `K[1]` are those with a form of class `(3, δ₁)`.
* **`CRData.sec`**: the section of `K → O` which `Ψ̄` maps to `½ (T ũ + J̃ T ũ j)`; `isScSmoothSection_sec`, **`sec_smul`**, `toForms_sec`: it is sc-smooth and equivariant; `sec_eq_zero_iff`.
* **`hasClassUniformizers_crData`**: every building over a closed manifold has a uniformizer with these data. `exists_crUniformizer_ellipsoid`: an example of height two.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

namespace FormData

variable (D : X.FormData)

/-! ## 1. The bundle and the action -/

/-- The total space `K = {(p, ξ)}`. -/
abbrev Total : Type 1 := D.model.Total

/-- The projection `K → O`. -/
abbrev proj : D.Total → X.Space := D.model.proj

/-- **The strong bundle `K → O`** over the M-polyfold `O`. -/
def bundle : StrongBundle X.polyfold D.proj := D.model.bundle ⟨_, X.center_mem⟩

theorem act_mem_K (f : X.Aut) {p : X.Sp 0} {ξ : X.Fm 0} (h : (p, ξ) ∈ D.model.K) : (act f p, formAct f 0 ξ) ∈ D.model.K := by
  have hp : p ∈ X.O := h.1
  have hp' : act f p ∈ X.O := act_mem f hp
  have h1 : ξ ∈ D.model.fib ⟨p, hp⟩ := (D.model.mem_K_iff_fib hp).1 h
  have h2 := D.act_mem_fib (p := ⟨p, hp⟩) (p' := ⟨act f p, hp'⟩) f rfl h1
  exact (D.model.mem_K_iff_fib hp').2 h2

/-- `f ∗ (p, ξ) = (f ∗ p, ξ ∘ Tf⁻¹)`. -/
def smulK (f : X.Aut) (k : D.Total) : D.Total := ULift.up ⟨(act f k.down.1.1, formAct f 0 k.down.1.2), D.act_mem_K f k.down.2⟩

lemma ext_K {k k' : D.Total} (h1 : k.down.1.1 = k'.down.1.1) (h2 : k.down.1.2 = k'.down.1.2) : k = k' := ULift.ext _ _ (Subtype.ext (Prod.ext h1 h2))

theorem smulK_refl (k : D.Total) : D.smulK (Building.Iso.refl _) k = k := by
  refine D.ext_K ?_ ?_
  · exact act_refl k.down.1.1
  · exact formAct_refl 0 k.down.1.2

theorem smulK_trans (f g : X.Aut) (k : D.Total) : D.smulK (f.trans g) k = D.smulK g (D.smulK f k) := by
  refine D.ext_K ?_ ?_
  · exact act_trans f g k.down.1.1
  · exact formAct_trans f g 0 k.down.1.2

/-- **The action** `f ∗ (p, ξ) = (f ∗ p, ξ ∘ Tf⁻¹)` of `G` on `K`. -/
instance action : MulAction X.Grp D.Total where
  smul f k := D.smulK f.down k
  one_smul k := D.smulK_refl k
  mul_smul f g k := D.smulK_trans g.down f.down k

theorem smul_val (f : X.Grp) (k : D.Total) : ((f • k).down : X.Sp 0 × X.Fm 0) = (act f.down k.down.1.1, formAct f.down 0 k.down.1.2) := rfl

theorem proj_smul (f : X.Grp) (k : D.Total) : D.proj (f • k) = f • D.proj k := rfl

/-- **`G` acts on `K → O` by strong bundle maps**: linear in the fibres, and sc-smooth for both filtrations. -/
theorem isStrongBundleMap_smul (f : X.Grp) : D.bundle.IsStrongBundleMap D.bundle (fun x => f • x) fun k => f • k :=
  RetractBundle.isStrongBundleMap ⟨_, X.center_mem⟩ ⟨_, X.center_mem⟩ (D := D.model) (D' := D.model) (A := fun _ => formAct f.down 0) (fun _ _ => rfl) (smooth_smul f) X.retr.relOpen
    X.retr.retract_subset (ScFibMap.const X.retr.relOpen (formAct f.down))

/-! ## 2. The data of a strong bundle uniformizer -/

/-- A bounded operator in the universe of the category. -/
def upOp (S : X.Fm 0 →L[ℝ] X.Fm 0) : ULift.{1} (X.Fm 0) →L[ℝ] ULift.{1} (X.Fm 0) :=
  ((ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := X.Fm 0)).symm : X.Fm 0 →L[ℝ] _).comp (S.comp ((ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := X.Fm 0)) : ULift.{1} (X.Fm 0) →L[ℝ] _))

lemma upOp_down (S : X.Fm 0 →L[ℝ] X.Fm 0) (v : ULift.{1} (X.Fm 0)) : (upOp S v).down = S v.down := rfl

/-- The fibres `L(p) = {ξ | ρ_a ξ = ξ, Pr(w_p) ξ = ξ}` with the action `ξ ↦ ξ ∘ Tf⁻¹`. -/
def rep (hX : X.IsFull) : GwIsoBunRep (X.uniformizer hX) (ULift.{1} (X.Fm 0)) where
  L x := (D.model.fib (show X.Space from x).down).comap (ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := X.Fm 0)).toLinearEquiv.toLinearMap
  isClosed_L x := (D.model.isClosed_fib _).preimage (ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := X.Fm 0)).continuous
  act f := upOp (formAct (show X.Grp from f).down 0)
  act_one v := by
    refine ULift.ext _ _ ((upOp_down _ v).trans ?_)
    exact formAct_refl 0 v.down
  act_mul f g v := by
    refine ULift.ext _ _ ((upOp_down _ v).trans ?_)
    exact formAct_trans (show X.Grp from g).down (show X.Grp from f).down 0 v.down
  act_mem f x _ hv := D.act_mem_fib (p := (show X.Space from x).down) (p' := ((show X.Grp from f) • (show X.Space from x)).down) (show X.Grp from f).down rfl hv

/-- `L(p)` in the universe of the category. -/
def upL (S : Submodule ℝ (X.Fm 0)) : S ≃L[ℝ] S.comap (ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := X.Fm 0)).toLinearEquiv.toLinearMap where
  toFun v := ⟨ULift.up v.1, v.2⟩
  invFun v := ⟨v.1.down, v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _

/-- The fibre of `K` over `x` is `L(x)`. -/
def fibL (x : X.Space) : (D.model.proj ⁻¹' {x}) ≃L[ℝ] (D.model.fib x.down).comap (ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := X.Fm 0)).toLinearEquiv.toLinearMap := (D.model.fibCLE x).trans (upL _)

/-- **The data of a strong bundle uniformizer over the chart `X`** (14.5, 15.1): the strong bundle `K → O`, the action of `G` by strong bundle maps, and the fibres `L(p)`. -/
def bundleData (hX : X.IsFull) : GwIsoBunData (X.uniformizer hX) (ULift.{1} (X.Fm 0)) where
  rep := D.rep hX
  K := D.Total
  p := D.proj
  addK x := D.fibAddCommGroup x
  modK x := D.fibModule x
  B := D.bundle
  actK := D.action
  p_smul _ _ := rfl
  isStrongBundleMap_smul f := D.isStrongBundleMap_smul f
  fiber x := D.fibL x
  fiber_smul _ _ := rfl

/-! ## 3. The fibres are the forms along `Ψ(p)` -/

/-- The fibre of `K` over `x` as a level of the model. -/
def fibLvl (x : X.Space) : (D.model.proj ⁻¹' {x}) ≃ₗ[ℝ] X.Fm.levelSub (D.model.fib x.down) 0 :=
  (D.model.fibCLE x).toLinearEquiv.trans (LinearEquiv.ofEq _ _ (X.Fm.levelSub_zero (D.model.fib x.down)).symm)

theorem fibLvl_val (x : X.Space) (k : D.model.proj ⁻¹' {x}) : (D.fibLvl x k).1 = k.1.down.1.2 := rfl

/-- **The bijection `Ψ̄(p, ·)`, `ξ ↦ ⊕̂(ξ) ∘ χ`** (14.5), from the fibre of `K` over `p` to the space `μ(Ψ(p))` of the `(0,1)`-forms along `Ψ(p)`. -/
def toForms (x : X.Space) : (D.model.proj ⁻¹' {x}) ≃ₗ[ℝ] (glued x.down.1 x.down.2).mu δ 0 := (D.fibLvl x).trans (D.fibreEquiv₀ x.down (m := 0) (Nat.zero_le 1))

/-- **It carries the action of `f` to the action of the morphism `Ψ(p) → Ψ(f ∗ p)`** on the forms. -/
theorem toForms_smul (f : X.Grp) (x : X.Space) (k : D.Total) (hk : D.proj k = x) :
    D.toForms (f • x) ⟨f • k, (D.proj_smul f k).trans (congrArg (f • ·) hk)⟩ = (famIso f.down x.down.2 (f • x).down.2 rfl).act 0 (D.toForms x ⟨k, hk⟩) := by
  subst hk
  exact D.fibreEquiv_act (p := (D.proj k).down) (p' := (f • D.proj k).down) f.down rfl Building.isLevel_zero Building.isLevel_zero (Nat.zero_le 1) (Nat.zero_le 1) _
    (fun _ hy => famIso_pr _ _ _ _ hy) (D.fibLvl _ ⟨k, rfl⟩)

/-- **The second filtration**: `k` is a point of `K[1]` if and only if its form along `Ψ(p)` is of class `(3, δ₁)`. -/
theorem mem_oneSet_iff (x : X.Space) (k : D.Total) (hk : D.proj k = x) : k ∈ D.bundle.oneSet ↔ (D.toForms x ⟨k, hk⟩).1 ∈ (glued x.down.1 x.down.2).mu δ 1 := by
  refine (RetractBundle.mem_oneSet (D := D.model) ⟨_, X.center_mem⟩).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨η, hη⟩
    have h1 : η ∈ X.Fm.levelSub (D.model.fib x.down) 1 := by
      have h2 : k.down.1.2 ∈ D.model.fib x.down := (D.fibLvl x ⟨k, hk⟩).2
      rw [ScBanach.mem_levelSub]; exact (congrArg (· ∈ D.model.fib x.down) hη).mpr h2
    have h3 := D.fibreEquiv_val_eq x.down (m₀ := 0) Building.isLevel_zero (le_refl 1) (Nat.zero_le 1) ⟨η, h1⟩ (D.fibLvl x ⟨k, hk⟩) (hη.trans (X.Fm.toBase_zero _).symm)
    exact (congrArg (· ∈ (glued x.down.1 x.down.2).mu δ 1) h3).mp (D.fibreEquiv₀ x.down (m := 1) le_rfl ⟨η, h1⟩).2
  · obtain ⟨η, hη⟩ := (D.fibreEquiv₀ x.down (m := 1) le_rfl).surjective ⟨_, h⟩
    have h1 : X.Fm.toBase 1 η.1 ∈ X.Fm.levelSub (D.model.fib x.down) 0 := by rw [ScBanach.levelSub_zero]; exact η.2
    have h3 := D.fibreEquiv_val_eq x.down (m₀ := 0) Building.isLevel_zero (le_refl 1) (Nat.zero_le 1) η ⟨_, h1⟩ (X.Fm.toBase_zero _).symm
    have h4 := (D.fibreEquiv₀ x.down (m := 0) (Nat.zero_le 1)).injective (Subtype.ext (h3.symm.trans (congrArg Subtype.val hη)))
    exact ⟨η.1, congrArg Subtype.val h4⟩

end FormData

/-! ## 4. The Cauchy–Riemann section -/

namespace CRData

variable (D : X.CRData)

/-- **The Cauchy–Riemann section** `p ↦ (p, s(p))` of `K → O`. -/
def sec : X.Space → D.Total := D.model.sec D.model_sec

theorem proj_sec (x : X.Space) : D.proj (D.sec x) = x := rfl

/-- **It is an sc-smooth section** (15.2 in the chart). -/
theorem isScSmoothSection_sec : D.bundle.IsScSmoothSection D.sec := D.isScSmoothSection ⟨_, X.center_mem⟩

/-- **It is equivariant**: `s(f ∗ p) = f ∗ s(p)`. -/
theorem sec_smul (f : X.Grp) (x : X.Space) : D.sec (f • x) = f • D.sec x := by
  refine D.ext_K rfl ?_
  exact D.sec_act f.down (p := x.down) (p' := (f • x).down) rfl

/-- **It is the section `½ (T ũ + J̃ T ũ j)`** on the building `Ψ(p)`. -/
theorem toForms_sec (x : X.Space) : (D.toForms x ⟨D.sec x, rfl⟩).1 = (glued x.down.1 x.down.2).crSection δ := D.cr x.down

/-- **Its zeros are the solutions of the Cauchy–Riemann equation.** -/
theorem sec_eq_zero_iff (x : X.Space) : D.s x.down.1 = 0 ↔ (glued x.down.1 x.down.2).crSection δ = 0 := by
  rw [← D.toForms_sec x]
  constructor
  · intro h
    have h1 : (D.fibLvl x ⟨D.sec x, rfl⟩) = 0 := Subtype.ext h
    change (D.fibreEquiv₀ x.down (m := 0) (Nat.zero_le 1) (D.fibLvl x ⟨D.sec x, rfl⟩)).1 = 0
    rw [h1, map_zero]; rfl
  · intro h
    have h1 : D.fibreEquiv₀ x.down (m := 0) (Nat.zero_le 1) (D.fibLvl x ⟨D.sec x, rfl⟩) = 0 := Subtype.ext h
    exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).1 h1)

end CRData

/-! ## 5. Existence -/

/-- For a closed manifold the data exist for all sufficiently small parameter sets. -/
theorem exists_nhds_nonempty_crData [CompactSpace Q] (X : ChartData δ) : ∃ W ∈ 𝓝 X.center, ∀ (U : Set (X.Sp 0)) (h1 : IsOpen U) (h2 : X.center ∈ U) (h3 : X.𝓕.IsInvariant X.h₀ X.hP U) (h4 : U ⊆ X.U),
    U ⊆ W → Nonempty (X.withU U h1 h2 h3 h4).CRData :=
  X.exists_nhds_crData (.of_compactSpace X.L.smooth X.L.embedding.injective X.L.immersion)

end ChartData

variable (δ) in
/-- **Every isomorphism class of stable buildings over a closed manifold has a uniformizer with a strong bundle and a Cauchy–Riemann section.** -/
theorem hasClassUniformizers_crData [CompactSpace Q] : (buildingUniformizers δ fun X => Nonempty X.CRData).HasClassUniformizers := hasClassUniformizers fun X => X.exists_nhds_nonempty_crData

open Ellipsoid in
/-- **An example**: over the ellipsoid `S³` with an irrational parameter there are full data for a chart at a building of height two (`X.B.top = 1`) with a strong bundle and a Cauchy–Riemann section. -/
theorem exists_crUniformizer_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ), X.IsFull ∧ X.B.top = 1 ∧ Nonempty X.CRData := by
  obtain ⟨δ, X, h1, -, -⟩ := exists_full_chartData_ellipsoid hb hirr
  obtain ⟨W, hW, h2⟩ := X.exists_nhds_nonempty_crData
  obtain ⟨U, a1, a2, a3, a4, h3, -, h4⟩ := X.exists_isFull hW
  exact ⟨δ, X.withU U a1 a2 a3 a4, h4, h1, h2 U a1 a2 a3 a4 h3⟩

end SFT
