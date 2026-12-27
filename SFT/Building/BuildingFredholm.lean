import SFT.Building.BuildingTheorem
import Polyfold.Chapter18.FredholmSectionFunctors
import GWMemoir.G2C7

/-!
# The Cauchy–Riemann section over the space of stable buildings is sc-Fredholm, given the germs at the centres of charts and the regularity in the charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3 and §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.16, 3.6.4 and 16.6.1;
HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11.

* **`isFredholm_naturalSection`**: the section of a strong polyfold bundle which is given by a natural family of vectors is sc-Fredholm if it is a tame sc-Fredholm section in every chart.
* **`CRChart.isScFredholmGermTame_of_trans`**: if a transition carries `x` to `y`, and the Cauchy–Riemann section of the second chart has a tame sc-Fredholm germ at `y`, then the one of the first chart has
  a tame sc-Fredholm germ at `x`.
* `HasCentredGerm δ 𝒞 α`: the hypothesis on the germs: the building `α` is isomorphic to the centre of a chart in which the Cauchy–Riemann section has a tame sc-Fredholm germ at the centre.
* `IsRegularizingInCharts δ 𝒞`: the hypothesis on the regularity: in every chart the section is regularizing (HWZ, Definition 3.1.16 (1)).
* `SmoothPointsAreSmooth δ 𝒞`: a smooth point of a chart is a building of class `(3 + m, δ_m)` for all `m`.
* **`isFredholm_dbarJ`**, **`isFredholm_dbarJ_closed`**: under these three hypotheses `∂̄_J̃` is an sc-Fredholm section of the strong polyfold bundle over the space of stable buildings.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SFT

/-! ## 1. Sections given by natural families -/

section Natural

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle
open GWMemoir BundleChartOver StrongPolyfoldBundleConstruction

variable {C : GCT.{1}} {μ : BanachFunctor C.toGroupoidalCategory} {S : C.PolyfoldConstruction} {κ : Type*} {Ψ : κ → S.Unif} {D : ∀ i, BundleChartOver μ (Ψ i).1}
  (hB : IsBundleTrans D) (hcov : IsCovering Ψ) (hZ : S.IsZhou) (hE : S.IsEffective) (hF : ∀ i q, (Ψ i).1 ∈ S.F ((Ψ i).1.obj q))
  {σ : ∀ α : C.Obj, μ.V α} (hσ : ∀ φ : C.Mor, μ.map φ (σ (C.toGroupoidStr.src φ)) = σ (C.toGroupoidStr.tgt φ))
  {s : ∀ i, (Ψ i).1.O → (D i).K} (hs : ∀ i, (D i).B.IsScSmoothSection (s i)) (hsσ : ∀ i q, (D i).obj (s i q) = μ.objMk _ (σ ((Ψ i).1.obj q)))

include hsσ in
/-- In every model the section functor `x ↦ (x, σ(Ψ(x)))` is tame sc-Fredholm, if the sections `s i` in the charts are. -/
theorem isScFredholmSectionTame_modelSection (hfr : ∀ i, (D i).B.IsScFredholmSectionTame (s i)) {ι : Type 1} (Ψb : ι → (bundlePre D hB hcov).Unif) :
    ((bundlePre D hB hcov).modelSEP Ψb).B.IsScFredholmSectionTame (modelSection (bundlePre D hB hcov) Ψb σ) := by
  rw [eq_sigmaSection_pieces (p := fun i => (Ψb i).1.p) (modelSection (bundlePre D hB hcov) Ψb σ) (isSection_modelSection (bundlePre D hB hcov) Ψb σ)]
  refine (isScFredholmSectionTame_sigma_iff (fun i => (Ψb i).1.B) _).2 fun j => ?_
  have hobj : ∀ z, (Ψb j).1.obj (sectionPiece (p := fun i => (Ψb i).1.p) (modelSection (bundlePre D hB hcov) Ψb σ) (isSection_modelSection (bundlePre D hB hcov) Ψb σ) j z) =
      μ.objMk _ (σ ((Ψb j).1.base.obj z)) := fun z => by
    have h1 := bundleModelObj_modelSection (bundlePre D hB hcov) Ψb σ ⟨j, z⟩
    have h2 := mk_sigmaLift (Y := fun i => (Ψb i).1.K) j (modelSection (bundlePre D hB hcov) Ψb σ ⟨j, z⟩) (congrArg Sigma.fst (modelP_modelSection (bundlePre D hB hcov) Ψb σ ⟨j, z⟩))
    rw [← h2] at h1
    exact h1
  revert hobj
  generalize sectionPiece (p := fun i => (Ψb i).1.p) (modelSection (bundlePre D hB hcov) Ψb σ) (isSection_modelSection (bundlePre D hB hcov) Ψb σ) j = f
  revert f
  obtain ⟨Φ, α, i, rfl, hi⟩ := Ψb j
  intro f hobj
  have : f = s i := funext fun z => (D i).obj_injective ((hobj z).trans (hsσ i z).symm)
  rw [this]
  exact hfr i

/-- **The section `[α] ↦ [(α, σ(α))]` is sc-Fredholm** (HWZ, Definition 16.6.1), if it is given by tame sc-Fredholm sections in the charts. -/
theorem isFredholm_naturalSection (hfr : ∀ i, (D i).B.IsScFredholmSectionTame (s i)) : (naturalSection D hB hcov hZ hE hF hσ hs hsσ).IsFredholm := by
  let c := (exists_bundleCoveringFamily (bundlePre D hB hcov) (hasBundleUniformizersOnClasses hB hcov hF)).some
  have hF' := modelSection_mem_sectionFunctors (bundlePre D hB hcov) c.Ψ (σ := σ) hσ (isScSmoothSection_modelSection hB hcov hs hsσ c.Ψ)
  let a : StrongPolyfoldBundle.SectionRep (bundleClass D hB hcov hZ hE hF) := sectionRepOfFunctor (g2cStructure hZ hE (bundleConstruction D hB hcov) (proposition_3_39 hB hcov) c) rfl _ hF'
  have e : Quotient.mk _ a = naturalSection D hB hcov hZ hE hF hσ hs hsσ := by
    refine StrongPolyfoldBundle.ScSection.ext_toFun (funext fun z => ?_)
    obtain ⟨x, rfl⟩ := a.S.surjective_γπ z
    refine (a.comm x).trans ?_
    refine Eq.trans ?_ (naturalSection_apply hB hcov hZ hE hF hσ hs hsσ _).symm
    exact congrArg μ.groupoid.π (bundleModelObj_modelSection (bundlePre D hB hcov) c.Ψ σ x)
  exact ⟨a, e, hF', (isScFredholmSectionTame_modelSection hB hcov hsσ hfr c.Ψ).toIsScFredholmSection⟩

end Natural

/-! ## 2. The germs in the charts -/

open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle
open BuildingDisks NodedSurface ChartData ChartData.FormData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

/-- **A map which is linear in linear coordinates of the fibres is linear on the fibres.** -/
theorem fibLin_of_equiv {X X' Y Y' : Type*} {P : Y → X} {P' : Y' → X'} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
    {ϕ : X → X'} {Θ : Y → Y'} {x y : X} (hxy : y = x) {M M' : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup M'] [Module ℝ M'] (e : (P ⁻¹' {y}) ≃ₗ[ℝ] M) (e' : (P' ⁻¹' {ϕ x}) ≃ₗ[ℝ] M') (T : M ≃ₗ[ℝ] M')
    (h : ∀ (k : Y) (hk : P k = y), ∃ hk' : P' (Θ k) = ϕ x, e' ⟨Θ k, hk'⟩ = T (e ⟨k, hk⟩)) :
    ∃ hv : ∀ k : P ⁻¹' {x}, P' (Θ k) = ϕ x, IsLinearMap ℝ (fiberMapOf P P' Θ (x := x) (x' := ϕ x) hv) := by
  subst hxy
  have hv : ∀ k : P ⁻¹' {y}, P' (Θ k) = ϕ y := fun k => (h k.1 k.2).choose
  have hT : ∀ k : P ⁻¹' {y}, e' (fiberMapOf P P' Θ (x := y) (x' := ϕ y) hv k) = T (e k) := fun k => (h k.1 k.2).choose_spec
  refine ⟨hv, fun k k' => e'.injective ?_, fun t k => e'.injective ?_⟩
  · rw [hT, map_add, map_add, map_add, hT, hT]
  · rw [hT, map_smul, map_smul, map_smul, hT]

section Charts

variable [HasProperEmbedding E Q] {X X' : ChartData δ} {hX : X.IsFull} {hX' : X'.IsFull} {D : X.CRData} {D' : X'.CRData}

/-- The form of the value of the section. -/
theorem toForms_sec_of_eq {x y : X.Space} (hy : D.proj (D.sec x) = y) : D.toForms y ⟨D.sec x, hy⟩ = ⟨_, Building.crSection_mem (glued y.down.1 y.down.2)⟩ := by
  subst hy; exact Subtype.ext (D.toForms_sec x)

/-- **A map over a transition which is the pull-back of forms carries the Cauchy–Riemann section to the Cauchy–Riemann section.** -/
theorem map_sec_of_forms (b : (X.uniformizer hX).Trans (X'.uniformizer hX')) {x : X.Space} (hx : trSrc b = x) {k' : D'.Total}
    (h : ∀ hk : D.proj (D.sec x) = trSrc b, ∃ hk' : D'.proj k' = trTgt b, D'.toForms (trTgt b) ⟨k', hk'⟩ = (trIso b).act 0 (D.toForms (trSrc b) ⟨D.sec x, hk⟩)) : k' = D'.sec (trTgt b) := by
  obtain ⟨h1, h2⟩ := h hx.symm
  have h3 := (h2.trans (congrArg ((trIso b).act 0) (toForms_sec_of_eq (D := D) hx.symm))).trans (Building.act_crSection (trIso b))
  exact congrArg Subtype.val ((D'.toForms _).injective (h3.trans (toForms_sec_of_eq (D := D') (D'.proj_sec (trTgt b))).symm))

/-- **The germs correspond under a local strong bundle isomorphism which is the pull-back of forms.** -/
theorem isScFredholmGermTame_of_forms {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {V : Set X.Space} {V' : Set X'.Space} {Θ : D.Total → D'.Total} {f : X.Space → X'.Space}
    (hf : ∀ x, f x = trTgt (Φ x)) (hl : MBLocIso D.bundle D'.bundle f Θ V V') (hs : ∀ x ∈ V, trSrc (Φ x) = x)
    (hΘ : ∀ x ∈ V, ∀ (k : D.Total) (hk : D.proj k = trSrc (Φ x)), ∃ hk' : D'.proj (Θ k) = trTgt (Φ x), D'.toForms (trTgt (Φ x)) ⟨Θ k, hk'⟩ = (trIso (Φ x)).act 0 (D.toForms (trSrc (Φ x)) ⟨k, hk⟩))
    {x₀ : X.Space} (hx₀ : x₀ ∈ V) (h : D'.bundle.IsScFredholmGermTame D'.sec (f x₀)) : D.bundle.IsScFredholmGermTame D.sec x₀ := by
  obtain rfl : f = fun x => trTgt (Φ x) := funext hf
  have hlin : G2cFibLin D.proj D'.proj (fun x => trTgt (Φ x)) Θ V := fun x hx =>
    fibLin_of_equiv (P := D.proj) (P' := D'.proj) (ϕ := fun x => trTgt (Φ x)) (hs x hx) (D.toForms _) (D'.toForms _) ((trIso (Φ x)).act (d := δ) 0) (hΘ x hx)
  have hsec : ∀ x ∈ V, Θ (D.sec x) = D'.sec (trTgt (Φ x)) := fun x hx => map_sec_of_forms (Φ x) (hs x hx) (hΘ x hx (D.sec x))
  exact (hl.toLocalIso hlin).isScFredholmGermTame (g2c_eqOn_of_comm (hl.toLocalIso hlin) (fun x => D.proj_sec x) hsec) (fun y => D'.proj_sec y) hx₀ h

variable (𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞))

include 𝒬 in
/-- **The germs of the Cauchy–Riemann sections of two charts correspond under the transitions.** -/
theorem CRChart.isScFredholmGermTame_of_trans (H₃ : FibreTransitions δ 𝒞) (i j : CRChart δ 𝒞) (a : (i.X.uniformizer i.full).Trans (j.X.uniformizer j.full))
    (h : j.D.bundle.IsScFredholmGermTame j.D.sec (trTgt a)) : i.D.bundle.IsScFredholmGermTame i.D.sec (trSrc a) := by
  obtain ⟨S, hdS, hS, haS, h0, hs, ⟨g, hd⟩, hcs⟩ := 𝒬.T_germ (Ψ := i.unif) (Ψ' := j.unif) a
  have c := (buildingCS_iff i.unif.2 j.unif.2).1 hcs
  obtain ⟨V, V', Θ, hVS, haV, hl, hΘ⟩ := exists_mbLocIso (H₃ i j) (H₃ j i) c hS hs hd haS
  refine isScFredholmGermTame_of_forms (fun _ => rfl) hl (fun x hx => hs x (hVS hx)) hΘ haV ?_
  exact (congrArg (fun b : (i.X.uniformizer i.full).Trans (j.X.uniformizer j.full) => j.D.bundle.IsScFredholmGermTame j.D.sec (trTgt b)) h0).mpr h

variable (δ 𝒞) in
/-- **The hypothesis on the germs** at the building `α`: it is isomorphic to the centre of a chart in which the Cauchy–Riemann section has a tame sc-Fredholm germ at the centre (HWZ, Definition 3.6.3). -/
def HasCentredGerm (α : Building H 3 (δ.δ 0).δ) : Prop :=
  ∃ j : CRChart δ 𝒞, Nonempty (Building.Iso (bld j.X.hB) α) ∧ j.D.bundle.IsScFredholmGermTame j.D.sec j.X.centerPt

variable (δ 𝒞) in
/-- **The hypothesis on the regularity** (HWZ, Definition 3.1.16 (1)): in every chart, if `x` is on level `m` and the value of the Cauchy–Riemann section at `x` is on level `m + 1` of the fibre, then `x` is on
level `m + 1`. -/
def IsRegularizingInCharts : Prop :=
  ∀ (i : CRChart δ 𝒞) (m : ℕ), ∀ x ∈ i.X.polyfold.levelSet m, i.D.sec x ∈ i.D.bundle.doubleLevel m (m + 1) → x ∈ i.X.polyfold.levelSet (m + 1)

variable (δ 𝒞) in
/-- **The smooth points of the charts are the buildings of all classes**: if `x` is a smooth point of a chart, then `Ψ(x)` is of class `(3 + m, δ_m)` for all `m`. -/
def SmoothPointsAreSmooth : Prop :=
  ∀ (i : CRChart δ 𝒞), ∀ x ∈ i.X.polyfold.smoothSet, ∀ m, (glued x.down.1 x.down.2).IsLevel δ m

include 𝒬 in
/-- The germ at every point of a chart whose building has the property `HasCentredGerm`. -/
theorem HasCentredGerm.isScFredholmGermTame (H₃ : FibreTransitions δ 𝒞) (i : CRChart δ 𝒞) (x : i.X.Space) (h : HasCentredGerm δ 𝒞 (glued x.down.1 x.down.2)) : i.D.bundle.IsScFredholmGermTame i.D.sec x := by
  obtain ⟨j, ⟨e⟩, hj⟩ := h
  obtain ⟨Φ, -⟩ := j.X.exists_isoCenter
  have h1 : (buildings δ).π (ChartData.obj x) = (buildings δ).π (ChartData.obj j.X.centerPt) := (namedBuildings_π_eq_iff _ _ _ _ _).2 ⟨e.symm.trans Φ⟩
  obtain ⟨φ, h2, h3⟩ := (GroupoidStr.π_eq_π_iff _).1 h1
  exact CRChart.isScFredholmGermTame_of_trans 𝒬 H₃ i j ⟨x, φ, j.X.centerPt, h2, h3⟩ hj

include 𝒬 in
/-- **In every chart the Cauchy–Riemann section is a tame sc-Fredholm section** (HWZ, Definitions 3.1.16 and 3.6.4), under the three hypotheses. -/
theorem CRChart.isScFredholmSectionTame (H₃ : FibreTransitions δ 𝒞) (hreg : IsRegularizingInCharts δ 𝒞) (hsm : SmoothPointsAreSmooth δ 𝒞) (hgerm : ∀ α : Building H 3 (δ.δ 0).δ, (∀ m, α.IsLevel δ m) → HasCentredGerm δ 𝒞 α)
    (i : CRChart δ 𝒞) : i.D.bundle.IsScFredholmSectionTame i.D.sec := by
  have h : ∀ x ∈ i.X.polyfold.smoothSet, i.D.bundle.IsScFredholmGermTame i.D.sec x := fun x hx => (hgerm _ (hsm i x hx)).isScFredholmGermTame 𝒬 H₃ i x
  exact ⟨⟨i.D.isScSmoothSection_sec, hreg i, fun x hx => (h x hx).isScFredholmGerm⟩, h⟩

/-! ## 3. The section of the strong polyfold bundle -/

/-- **`∂̄_J̃` is an sc-Fredholm section** of the strong polyfold bundle `|ℰ_J| → |𝒮|` (HWZ, Definition 16.6.1; Fish–Hofer, Theorem 11.3), if the section is regularizing in the charts, the smooth points of the charts are buildings of
all classes, and every building of all classes has a chart centred at it in which the germ at the centre is tame sc-Fredholm. -/
theorem isFredholm_dbarJ [CompactSpace Q] (h𝒞 : HoldsForSmall 𝒞) (H₃ : FibreTransitions δ 𝒞) (hreg : IsRegularizingInCharts δ 𝒞) (hsm : SmoothPointsAreSmooth δ 𝒞)
    (hgerm : ∀ α : Building H 3 (δ.δ 0).δ, (∀ m, α.IsLevel δ m) → HasCentredGerm δ 𝒞 α) : (dbarJ 𝒬 h𝒞 H₃).IsFredholm :=
  isFredholm_naturalSection (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) _ _ _ _ _ _ _ _ fun i => i.isScFredholmSectionTame 𝒬 H₃ hreg hsm hgerm

end Charts

/-- **The case of all full charts over a closed manifold**: the section `f` of `dbar_theorem` is sc-Fredholm under the three hypotheses. -/
theorem isFredholm_dbarJ_closed [CompactSpace Q] (hreg : IsRegularizingInCharts δ fun _ => True) (hsm : SmoothPointsAreSmooth δ fun _ => True)
    (hgerm : ∀ α : Building H 3 (δ.δ 0).δ, (∀ m, α.IsLevel δ m) → HasCentredGerm δ (fun _ => True) α) :
    (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).IsFredholm := isFredholm_dbarJ _ _ _ hreg hsm hgerm

end SFT
