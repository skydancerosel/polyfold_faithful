import SFT.MarkedInvariance.UnionBranches
import SFT.Marked.PerturbationOver
import SFT.Invariance.SplitCount
import SFT.Invariance.UnionTangent

/-!
# The weighted branches at a union `a ⊔ β' ⊔ c`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 17 and 18.3.

Let `α` be a solution with one floor, `W₁ ∪ W₂` the whole surface and `c = W₁ ∩ W₂`, for example `W₁ = a ⊔ c` and `W₂ = β' ⊔ c`.

* `SplitsNear Λ h₁ h₂ hc`: near `α` the value of `Λ` is the product of the values at the three parts.
* `UnionSetup.ontoEach`: the variations of the building give all variations of each part.
* **`PerturbationOver.exists_branches_union`**: at every object over `α` there is a germ of variations with the parts `W₁`, `W₂`, `c`, such that each linearized branch `L` has a branch `κ(L)_b` at each part, related to `L` along the germ, and the sum of the weights of the `L` with the parts `K_b` is the product of the weights. The kernels can have any dimension, and nodes are allowed. Isomorphic components play no role here: `W₁` is one chosen part of the surface.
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

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **Near `α` the value of `Λ` is the product of the values at the three parts** `W₁`, `W₂`, `W₁ ∩ W₂`, for all coverings by parts which are near the given ones. -/
def SplitsNear (Λ : FormSpace δ → ℚ≥0) {α : Building H 3 (δ.δ 0).δ} {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) : Prop :=
  ∃ N N₁ N₂ N₃ : Set (BldSpace δ), (IsOpen N ∧ buildingClass δ α ∈ N) ∧ (IsOpen N₁ ∧ buildingClass δ (Building.part h₁) ∈ N₁) ∧ (IsOpen N₂ ∧ buildingClass δ (Building.part h₂) ∈ N₂) ∧ (IsOpen N₃ ∧ buildingClass δ (Building.part hc) ∈ N₃) ∧
    ∀ (γ : Building H 3 (δ.δ 0).δ) {V₁ V₂ : Set γ.dom.S} (h₁ : γ.data.IsPart V₁ 0 0) (h₂ : γ.data.IsPart V₂ 0 0) (hc : γ.data.IsPart (V₁ ∩ V₂) 0 0), V₁ ∪ V₂ = univ → buildingClass δ γ ∈ N → buildingClass δ (Building.part h₁) ∈ N₁ → buildingClass δ (Building.part h₂) ∈ N₂ → buildingClass δ (Building.part hc) ∈ N₃ →
      ∀ e : γ.Forms, Λ (formClass γ e) = Λ (formClass (Building.part h₁) (resPart h₁ e)) * Λ (formClass (Building.part h₂) (resPart h₂ e)) * Λ (formClass (Building.part hc) (resPart hc e))

/-- **The variations of the building give all variations of each part.** -/
theorem UnionSetup.ontoEach {x : R.S.A.X.PObj.Level 1} {F : UnionSetup R x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : IsSection R.S.A.P R.F)
    (hyb : ∀ k, R.S.A.X.PObj.levelVal 1 (F.xb k) ∈ R.S.A.X.PObj.smoothSet) : (partGerm G hR hF).OntoEach := fun k β => by
  obtain ⟨v, hv⟩ := dgb_surjective_union G hR hF (hyb := hyb) k ⟨_, chartVec_mem_T ((partGerm G hR hF).pointb hyb k) (congrArg _ β.2)⟩
  exact ⟨v, congrArg Subtype.val hv⟩

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
include h hR hF in
open Classical in
/-- The weighted branches at a union, for a given system of compatible charts. -/
theorem exists_branches_setup {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) (hu : W₁ ∪ W₂ = univ)
    (s₁ : IsSolutionFor 𝒰 Λ (Building.part h₁)) (s₂ : IsSolutionFor 𝒰 Λ (Building.part h₂)) (sc : IsSolutionFor 𝒰 Λ (Building.part hc)) (hv : SplitsNear Λ h₁ h₂ hc) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) 
    (F : UnionSetup R x (Fin 3)) {U : Set (F.X.Var 0)} (G : F.GermDom U) (hg : IsCommonGerm h₁ h₂ hc F.T F.Tb (F.germ G)) :
    (∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet) ∧
      ∃ κ : Op R x → ∀ b, Op R (F.xb b), (∀ L ∈ branchOps R Λ x, (∀ b, κ L b ∈ branchOps R Λ (F.xb b)) ∧ (F.germ G).Related L (κ L)) ∧
        ∀ K : ∀ b, Op R (F.xb b), (∑ L ∈ branchOps R Λ x, if κ L = K then linearization R.F (pullΛ R Λ) x L else 0) = ∏ b, linearization R.F (pullΛ R Λ) (F.xb b) (K b) := by
  have hs : IsSection R.S.A.P R.F := hF.1.1.1
  have hsm := fun {β : Building H 3 (δ.δ 0).δ} (hβ : IsSolutionFor 𝒰 Λ β) {y : R.S.A.Obj} (hy : R.g y = buildingClass δ β) => (h.exists_level hR hF hβ hy).choose_spec.2.1
  obtain ⟨f₁⟩ := hg.iso₁
  obtain ⟨f₂⟩ := hg.iso₂
  obtain ⟨fc⟩ := hg.isoc
  have hx1 : R.g (R.S.A.X.PObj.levelVal 1 (F.xb 0)) = buildingClass δ (Building.part h₁) := (class_bld (F.Tb 0)).trans (buildingClass_eq.2 ⟨f₁.symm⟩)
  have hx2 : R.g (R.S.A.X.PObj.levelVal 1 (F.xb 1)) = buildingClass δ (Building.part h₂) := (class_bld (F.Tb 1)).trans (buildingClass_eq.2 ⟨f₂.symm⟩)
  have hx3 : R.g (R.S.A.X.PObj.levelVal 1 (F.xb 2)) = buildingClass δ (Building.part hc) := (class_bld (F.Tb 2)).trans (buildingClass_eq.2 ⟨fc.symm⟩)
  have hxb : ∀ b, ∃ β : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ β ∧ R.g (R.S.A.X.PObj.levelVal 1 (F.xb b)) = buildingClass δ β := fun b => by
    fin_cases b
    exacts [⟨_, s₁, hx1⟩, ⟨_, s₂, hx2⟩, ⟨_, sc, hx3⟩]
  have hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet := fun b => let ⟨_, h1, h2⟩ := hxb b; hsm h1 h2
  have hΛ : partsΛ Λ Λ Λ = fun _ => Λ := funext fun b => by fin_cases b <;> rfl
  have t0 : Tendsto (F.germ G).pt (𝓝 0) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) := by
    have h3 := (F.germ G).continuousAt_pt.tendsto
    rwa [(F.germ G).pt_zero] at h3
  have tb : ∀ b, Tendsto ((F.germ G).ptb b) (𝓝 0) (𝓝 (R.S.A.X.PObj.levelVal 1 (F.xb b))) := fun b => by
    have h2 : ContinuousAt ((F.germ G).ptb b) 0 := (((F.germ G).cb b).φ.continuousOn_invFun.comp ((F.germ G).smooth_gb b).isSc1.isSc0.continuousOn_base ((F.germ G).maps_gb b)).continuousAt ((F.germ G).isOpen.mem_nhds (F.germ G).zero_mem)
    have h3 := h2.tendsto
    rwa [(F.germ G).ptb_zero] at h3
  have hprod : (UnionSetup.partGerm G hR hs).toVarGerm.IsProductAlong (pullΛ R Λ) fun _ => pullΛ R Λ := by
    obtain ⟨N, N₁, N₂, N₃, ⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, ⟨g, g'⟩, hN⟩ := hv
    have h4 := commonGermProduct R h₁ h₂ hc F.T F.Tb (UnionSetup.partGerm G hR hs) hg (Λ := Λ) (Λ₁ := Λ) (Λ₂ := Λ) (Λc := Λ) (by
      filter_upwards [MarkedPerturbation.eventually_class_mem F.T t0 a (hx ▸ a'), MarkedPerturbation.eventually_class_mem (F.Tb 0) (tb 0) b (hx1 ▸ b'), MarkedPerturbation.eventually_class_mem (F.Tb 1) (tb 1) c (hx2 ▸ c'),
        MarkedPerturbation.eventually_class_mem (F.Tb 2) (tb 2) g (hx3 ▸ g')] with w m0 m1 m2 m3
      intro V₁ V₂ k₁ k₂ k₃ hV i₁ i₂ i₃ e
      exact hN _ k₁ k₂ k₃ hV m0 (buildingClass_eq.2 i₁ ▸ m1) (buildingClass_eq.2 i₂ ▸ m2) (buildingClass_eq.2 i₃ ▸ m3) e)
    rwa [hΛ] at h4
  have hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by rw [pullΛ_section hR hs Λ hx]; exact hα.2
  obtain ⟨κ, h1, h2⟩ := PartGerm.exists_unionBranches hF (UnionSetup.ontoEach G hR hs hyb) hprod (h.nonempty_localLinData (hx ▸ hα.1)).some (fun b => let ⟨_, h1, h2⟩ := hxb b; h.nonempty_localLinData (h2 ▸ h1.1)) hpos
  exact ⟨hyb, κ, h1, fun K => (Finset.sum_congr rfl fun L _ => by congr).trans (h2 K)⟩

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
include h hR hF in
open Classical in
/-- **The weighted branches at a union are products of those at the parts.** -/
theorem exists_branches_union {α : Building H 3 (δ.δ 0).δ} (ht : α.data.top = 0) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) (hα : IsSolutionFor 𝒰 Λ α) {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) (hu : W₁ ∪ W₂ = univ)
    (s₁ : IsSolutionFor 𝒰 Λ (Building.part h₁)) (s₂ : IsSolutionFor 𝒰 Λ (Building.part h₂)) (sc : IsSolutionFor 𝒰 Λ (Building.part hc)) (hv : SplitsNear Λ h₁ h₂ hc) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    ∃ (F : UnionSetup R x (Fin 3)) (U : Set (F.X.Var 0)) (G : F.GermDom U), IsCommonGerm h₁ h₂ hc F.T F.Tb (F.germ G) ∧ (∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet) ∧
      ∃ κ : Op R x → ∀ b, Op R (F.xb b), (∀ L ∈ branchOps R Λ x, (∀ b, κ L b ∈ branchOps R Λ (F.xb b)) ∧ (F.germ G).Related L (κ L)) ∧
        ∀ K : ∀ b, Op R (F.xb b), (∑ L ∈ branchOps R Λ x, if κ L = K then linearization R.F (pullΛ R Λ) x L else 0) = ∏ b, linearization R.F (pullΛ R Λ) (F.xb b) (K b) := by
  have hys := (h.exists_level hR hF hα hx).choose_spec.2.1
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x)
  obtain ⟨f₀⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld T T.mem).symm)
  obtain ⟨F, g, -, hg⟩ := exists_commonSetup hys T T.mem f₀ ht hcyl h₁ h₂ hc hu
  obtain ⟨U, G, -⟩ := F.exists_germDom univ_mem
  exact ⟨F, U, G, hg U G, h.exists_branches_setup hR hF hα h₁ h₂ hc hu s₁ s₂ sc hv hx F G (hg U G)⟩

end PerturbationOver

end SFT
