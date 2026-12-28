import SFT.MarkedInvariance.UnionGermAt
import SFT.MarkedInvariance.ShiftInvariance
import SFT.MarkedInvariance.SphereBoxes

/-!
# The sheets near a union and at its two parts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.3 and 9.5.

* `UnionSheets`: the sheets `Nᵢ` near `x`, over a union `x₁ ⊔ x₂ ⊔ c`, and the sheets at the two parts, in the coordinates (value of the sphere, rest). The weighted oriented tangent spaces of `Nᵢ × ℝᵏ` and of the products of the sheets at the two parts agree near the point, up to one sign.
* **`UnionCuts.exists_unionSheets`**: such sheets exist, with the sign `(-1)^{pk} s s₂`, where `s` is `unionListSign` and `s₂` is the sign of the sheet at the constant sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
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
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ} {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q}

variable (R 𝒰 Λ) in
/-- On the kernels at the solutions in `V` the form `ζ` is `η` in the coordinates `F`, with the derivative `T`. -/
def FormReads {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℕ} (V : Set R.S.A.Obj) (F : R.S.A.Obj → G) (T : R.S.A.X.PObj.TangentSpace → G) (ζ : R.S.A.baseEP.X.epForms p) (η : G → G [⋀^Fin p]→ₗ[ℝ] ℝ) : Prop :=
  ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y ∈ V → IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y) → ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support, ∀ v : Fin p → R.S.A.X.PObj.tangentFiber y, (∀ l, L (v l) = 0) → ζ.1 y v = η (F (R.S.A.X.PObj.levelVal 1 y)) fun l => T (v l).1

variable {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)}
  {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit ha W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x) (K : ∀ b : Fin 3, SphereCoords R 𝒰 Λ e q₁ q₀ (C.F.xb b))
  {m p p' : ℕ} (S : ClassStructure R 𝒰 Λ α.cls m x) (S₁ : ClassStructure R 𝒰 Λ (Building.part hW.right).cls (k + p') (C.F.xb 1)) (S₀ : ClassStructure R 𝒰 Λ (Building.part hW.left).cls (k + p) (C.F.xb 0))

set_option maxHeartbeats 1600000 in
-- the sheets at three objects
/-- **The sheets near a union and at its two parts**, in the coordinates `K`. -/
structure UnionSheets (hd : m + k = k + p' + (k + p)) (U U₁ U₀ : Set R.S.A.Obj) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) where
  /-- the neighbourhood of `x` -/
  V : Set R.S.A.Obj
  /-- the neighbourhood of the object over `x₂ ⊔ c` -/
  V₁ : Set R.S.A.Obj
  /-- the neighbourhood of the object over `x₁ ⊔ c` -/
  V₀ : Set R.S.A.Obj
  hV : IsOpen V
  hV₁ : IsOpen V₁
  hV₀ : IsOpen V₀
  /-- the charts of the sheets near `x` -/
  c : ∀ i, R.S.A.X.PObj.GraphChart m (S.M i ∩ V)
  /-- the charts of the sheets at the second part -/
  c₁ : ∀ i, R.S.A.X.PObj.GraphChart (k + p') (S₁.M i ∩ V₁)
  /-- the charts of the sheets at the first part -/
  c₀ : ∀ i, R.S.A.X.PObj.GraphChart (k + p) (S₀.M i ∩ V₀)
  hc : ∀ i, IsSheetMap (c i) (C.F' K) (C.T' K)
  hc₁ : ∀ i, IsSheetMap (c₁ i) (K 1).F (K 1).T
  hc₀ : ∀ i, IsSheetMap (c₀ i) (K 0).F (K 0).T
  mem : R.S.A.X.PObj.levelVal 1 x ∈ V
  mem₁ : R.S.A.X.PObj.levelVal 1 (C.F.xb 1) ∈ V₁
  mem₀ : R.S.A.X.PObj.levelVal 1 (C.F.xb 0) ∈ V₀
  sub : V ⊆ U
  sub₁ : V₁ ⊆ U₁
  sub₀ : V₀ ⊆ U₀
  sub' : V ⊆ S.U ∩ C.O
  sub₁' : V₁ ⊆ S₁.U ∩ (K 1).V
  sub₀' : V₀ ⊆ S₀.U ∩ (K 0).V
  cut₁ : ∀ a ∈ V, C.cut 1 a ∈ V₁
  cut₀ : ∀ a ∈ V, C.cut 0 a ∈ V₀
  sol : ∀ i, ∀ y ∈ S.M i ∩ V, IsOneSol R 𝒰 Λ y
  sol₁ : ∀ i, ∀ y ∈ S₁.M i ∩ V₁, IsOneSol R 𝒰 Λ y
  sol₀ : ∀ i, ∀ y ∈ S₀.M i ∩ V₀, IsOneSol R 𝒰 Λ y
  reg : ∀ i, ((hc i).imageSheet ((S.orient i).restrict hV).tangent).RegularAt ((K 1).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 1)), ((K 0).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 0))).2)
  reg₁ : ∀ i, ((hc₁ i).imageSheet ((S₁.orient i).restrict hV₁).tangent).RegularAt ((K 1).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 1)))
  reg₀ : ∀ i, ((hc₀ i).imageSheet ((S₀.orient i).restrict hV₀).tangent).RegularAt ((K 0).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 0)))
  main : ∀ (ζ : R.S.A.baseEP.X.epForms m) (η : (Par k × (K 1).G) × (K 0).G → ((Par k × (K 1).G) × (K 0).G) [⋀^Fin m]→ₗ[ℝ] ℝ), FormReads R 𝒰 Λ V (C.F' K) (C.T' K) ζ η →
    (∀ i (B : Set ((Par k × (K 1).G) × (K 0).G)), IntegrableOn (((hc i).imageSheet ((S.orient i).restrict hV).tangent).dens η) (((hc i).imageSheet ((S.orient i).restrict hV).tangent).par B)) ∧
      ∀ i (D : Set R.S.A.Obj) (B : Set ((Par k × (K 1).G) × (K 0).G)), MeasurableSet[borel R.S.A.Obj] D → D ⊆ V → (∀ b ∈ S.M i ∩ V, b ∈ D ↔ C.F' K b ∈ B) → ∀ y₀, partInteg (A := R.S.A.baseEP) (S.M i) (S.orient i) ζ y₀ D = ((hc i).imageSheet ((S.orient i).restrict hV).tangent).integ η B
  main₁ : ∀ (ζ : R.S.A.baseEP.X.epForms (k + p')) (η : Par k × (K 1).G → (Par k × (K 1).G) [⋀^Fin (k + p')]→ₗ[ℝ] ℝ), FormReads R 𝒰 Λ V₁ (K 1).F (K 1).T ζ η →
    (∀ i (B : Set (Par k × (K 1).G)), IntegrableOn (((hc₁ i).imageSheet ((S₁.orient i).restrict hV₁).tangent).dens η) (((hc₁ i).imageSheet ((S₁.orient i).restrict hV₁).tangent).par B)) ∧
      ∀ i (D : Set R.S.A.Obj) (B : Set (Par k × (K 1).G)), MeasurableSet[borel R.S.A.Obj] D → D ⊆ V₁ → (∀ b ∈ S₁.M i ∩ V₁, b ∈ D ↔ (K 1).F b ∈ B) → ∀ y₀, partInteg (A := R.S.A.baseEP) (S₁.M i) (S₁.orient i) ζ y₀ D = ((hc₁ i).imageSheet ((S₁.orient i).restrict hV₁).tangent).integ η B
  main₀ : ∀ (ζ : R.S.A.baseEP.X.epForms (k + p)) (η : Par k × (K 0).G → (Par k × (K 0).G) [⋀^Fin (k + p)]→ₗ[ℝ] ℝ), FormReads R 𝒰 Λ V₀ (K 0).F (K 0).T ζ η →
    (∀ i (B : Set (Par k × (K 0).G)), IntegrableOn (((hc₀ i).imageSheet ((S₀.orient i).restrict hV₀).tangent).dens η) (((hc₀ i).imageSheet ((S₀.orient i).restrict hV₀).tangent).par B)) ∧
      ∀ i (D : Set R.S.A.Obj) (B : Set (Par k × (K 0).G)), MeasurableSet[borel R.S.A.Obj] D → D ⊆ V₀ → (∀ b ∈ S₀.M i ∩ V₀, b ∈ D ↔ (K 0).F b ∈ B) → ∀ y₀, partInteg (A := R.S.A.baseEP) (S₀.M i) (S₀.orient i) ζ y₀ D = ((hc₀ i).imageSheet ((S₀.orient i).restrict hV₀).tangent).integ η B
  swap : ∀ᶠ y in 𝓝 (((K 1).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 1)), ((K 0).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 0))).2), ((K 0).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 0))).1),
    y.1 ∈ ⋃ i, ((hc i).imageSheet ((S.orient i).restrict hV).tangent).carrier → Sheet.tangentWeight (fun i => ((((hc i).imageSheet ((S.orient i).restrict hV).tangent).prod (Sheet.full k)).map (swapE k (K 1).G (K 0).G)).cast hd) (fun i => (S.σ i : ℝ)) (swapE k (K 1).G (K 0).G y) =
      Sheet.tangentWeight (fun z : S₁.ι × S₀.ι => (((hc₁ z.1).imageSheet ((S₁.orient z.1).restrict hV₁).tangent).prod ((hc₀ z.2).imageSheet ((S₀.orient z.2).restrict hV₀).tangent)).signed hε) (fun z => (S₁.σ z.1 : ℝ) * (S₀.σ z.2 : ℝ)) (swapE k (K 1).G (K 0).G y)
  swap₀ : Sheet.tangentWeight (fun i => ((((hc i).imageSheet ((S.orient i).restrict hV).tangent).prod (Sheet.full k)).map (swapE k (K 1).G (K 0).G)).cast hd) (fun i => (S.σ i : ℝ)) ((K 1).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 1)), (K 0).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 0))) =
      Sheet.tangentWeight (fun z : S₁.ι × S₀.ι => (((hc₁ z.1).imageSheet ((S₁.orient z.1).restrict hV₁).tangent).prod ((hc₀ z.2).imageSheet ((S₀.orient z.2).restrict hV₀).tangent)).signed hε) (fun z => (S₁.σ z.1 : ℝ) * (S₀.σ z.2 : ℝ)) ((K 1).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 1)), (K 0).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 0)))

variable {C K S S₁ S₀} (S₂ : ClassStructure R 𝒰 Λ (blockSphereCls (H := H)) (k + 0) (C.F.xb 2))

/-- An object of a level over a smooth object. -/
theorem exists_level_of_smooth {a : R.S.A.Obj} (hs : a ∈ R.S.A.X.PObj.smoothSet) : ∃ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = a :=
  ⟨R.S.A.X.PObj.levelMk 1 a (mem_iInter.1 hs 1), R.S.A.X.PObj.levelVal_levelMk 1 a _⟩

set_option maxHeartbeats 12800000 in
-- the sheets at four objects
/-- **The sheets near a union and at its two parts exist.** -/
theorem UnionCuts.exists_unionSheets (h : PerturbationOver R 𝒰 Λ) (hP : UnionPerturbation 𝒰 Λ) (hm : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → γ.IsMarked) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (hN : H.IsNondegenerate)
    (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) (hα : IsSolutionFor 𝒰 Λ α) (hok : α.cls.EndsOK 𝔉.orbPar)
    (hxs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hk : 0 < k) (hmp : m = k + p' + p) (hd : m + k = k + p' + (k + p))
    (hS : S.IsFor 𝒪) (hS₁ : S₁.IsFor 𝒪) (hS₀ : S₀.IsFor 𝒪) (hS₂ : S₂.IsFor 𝒪) (hSm : ∀ i, S.M i ∈ (R.S.A.baseEP.epFormsInftyEval m).msheets) (hSm₁ : ∀ i, S₁.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + p')).msheets) (hSm₀ : ∀ i, S₀.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + p)).msheets)
    (hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls m) (hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (C.F.xb b) ∈ cutPartSets R 𝒰 hW (cutDims (k + p) (k + p') k) b)
    (hSm₂ : ∀ i, S₂.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + 0)).msheets) {Y₂ : Set R.S.A.Obj} (hY₂ : IsOpen Y₂) (hxY₂ : R.S.A.X.PObj.levelVal 1 (C.F.xb 2) ∈ Y₂) {s₂ : ℚ}
    (hs₂ : ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y ∈ Y₂ → IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y) → ∃ (hys : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (L : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 y}), (linearization R.F (pullΛ R Λ) y).support = {L} ∧ linearization R.F (pullΛ R Λ) y L = 1 ∧
        (∀ t : Par k, ∃ v : R.S.A.X.PObj.tangentFiber y, L v = 0 ∧ (K 2).T v.1 = (t, 0)) ∧ ∀ v : Fin k → R.S.A.X.PObj.tangentFiber y, (∀ i, L (v i) = 0) → (∀ i, (K 2).T (v i).1 = (parBasis k i, 0)) → frameSign (linOr (isTameFredholm_rep hn hR).1.2 hys (𝒪.o (blockSphereCls (H := H)) (k + 0) _ hys) L) (fun i => (v i).1) = s₂)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hεs : ε = (-1 : ℝ) ^ (p * k) * (unionListSign hN 𝔉.orbPar L (Building.part hW.left).cls (Building.part hW.right).cls α.cls * s₂ : ℚ))
    {U U₁ U₀ : Set R.S.A.Obj} (hU : U ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x)) (hU₁ : U₁ ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 (C.F.xb 1))) (hU₀ : U₀ ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 (C.F.xb 0))) :
    Nonempty (UnionSheets C K S S₁ S₀ hd U U₁ U₀ hε) := by
  have hsol : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x) := ⟨α, hx, C.top, hα⟩
  have hsolb : ∀ b, IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 (C.F.xb b)) := fun b => by
    have h1 := ((C.eventually_values h hP hn hR hm K).self_of_nhds hsol).2.2.2.1 b
    rwa [C.cut_x b] at h1
  -- the sheets at the parts and their invariance
  obtain ⟨V₁, hV₁, c₁, hc₁, m₁, u₁, u₁', so₁, r₁, main₁⟩ := h.exists_sphere_sheets hn hR (K 1) (hsolb 1) (Nat.add_pos_left hk p') S₁ hS₁ hSm₁ hU₁
  obtain ⟨V₀, hV₀, c₀, hc₀, m₀, u₀, u₀', so₀, r₀, main₀⟩ := h.exists_sphere_sheets hn hR (K 0) (hsolb 0) (Nat.add_pos_left hk p) S₀ hS₀ hSm₀ hU₀
  obtain ⟨V₂, hV₂, c₂, hc₂, m₂, u₂, u₂', -, -, -⟩ := h.exists_sphere_sheets hn hR (K 2) (hsolb 2) (Nat.add_pos_left hk 0) S₂ hS₂ hSm₂ (hY₂.mem_nhds hxY₂)
  obtain ⟨A₁', hA₁', B₁', hB₁', sh₁⟩ := h.hasShiftInvariance hn hR e q₁ q₀ _ (K 1) _ _ (hsolb 1) S₁ V₁ hV₁ m₁ u₁' c₁ hc₁
  obtain ⟨A₀', hA₀', B₀', hB₀', sh₀⟩ := h.hasShiftInvariance hn hR e q₁ q₀ _ (K 0) _ _ (hsolb 0) S₀ V₀ hV₀ m₀ u₀' c₀ hc₀
  obtain ⟨A₁, sA₁, oA₁, mA₁⟩ := _root_.mem_nhds_iff.1 hA₁'
  obtain ⟨B₁, sB₁, oB₁, mB₁⟩ := _root_.mem_nhds_iff.1 hB₁'
  obtain ⟨A₀, sA₀, oA₀, mA₀⟩ := _root_.mem_nhds_iff.1 hA₀'
  obtain ⟨B₀, sB₀, oB₀, mB₀⟩ := _root_.mem_nhds_iff.1 hB₀'
  obtain ⟨V', hV', mV', hinj⟩ := C.exists_injOn K h hP hn hR hm hz
  -- the solutions near `x` have their parts in these sets
  have hcut : ∀ b {G : Set R.S.A.Obj}, G ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 (C.F.xb b)) → ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), C.cut b a ∈ G := fun b G hG =>
    ((C.smooth_cut b).continuousOn.continuousAt (C.isOpen_O.mem_nhds C.mem)).eventually_mem (by rw [C.cut_x]; exact hG)
  have hbox : ∀ b {A : Set (Par k)} {B : Set (K b).G}, IsOpen A → IsOpen B → (K b).F (R.S.A.X.PObj.levelVal 1 (C.F.xb b)) ∈ A ×ˢ B → (K b).V ∩ (K b).F ⁻¹' (A ×ˢ B) ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 (C.F.xb b)) := fun b A B oA oB hAB =>
    ((K b).continuousOn_F.isOpen_inter_preimage (K b).isOpen_V (oA.prod oB)).mem_nhds ⟨(K b).mem_V, hAB⟩
  have hG := ((((((C.eventually_values h hP hn hR hm K).and (C.eventually_derivs h hP hn hR hm K hz)).and (C.eventually_listBranches h hP hm hN hL 𝒪 hα hok hx hxi hxb)).and ((h.isOpen_indexClassPart _).eventually_mem hxi)).and
    ((hcut 1 (inter_mem (hV₁.mem_nhds m₁) ((h.isOpen_indexClassPart _).mem_nhds (hxb 1)))).and (hcut 0 (inter_mem (hV₀.mem_nhds m₀) ((h.isOpen_indexClassPart _).mem_nhds (hxb 0)))))).and ((hcut 2 (inter_mem (hV₂.mem_nhds m₂) ((h.isOpen_indexClassPart _).mem_nhds (hxb 2)))).and
    ((hcut 1 (hbox 1 oA₁ oB₁ ⟨mA₁, mB₁⟩)).and (hcut 0 (hbox 0 oA₀ oB₀ ⟨mA₀, mB₀⟩))))).and (hV'.eventually_mem mV')
  obtain ⟨V, hV, c, hc, m, u, u', so, r, main⟩ := h.exists_union_sheets C K hP hn hR hm hz hsol (show 0 < _ by omega) S hS hSm (inter_mem hU hG)
  -- the comparison at one solution in `V`
  have key : ∀ a ∈ V, IsOneSol R 𝒰 Λ a → ∀ t' ∈ A₀, Sheet.tangentWeight (fun i => ((((hc i).imageSheet ((S.orient i).restrict hV).tangent).prod (Sheet.full k)).map (swapE k (K 1).G (K 0).G)).cast hd) (fun i => (S.σ i : ℝ)) ((K 1).F (C.cut 1 a), (t', ((K 0).F (C.cut 0 a)).2)) =
      Sheet.tangentWeight (fun z : S₁.ι × S₀.ι => (((hc₁ z.1).imageSheet ((S₁.orient z.1).restrict hV₁).tangent).prod ((hc₀ z.2).imageSheet ((S₀.orient z.2).restrict hV₀).tangent)).signed hε) (fun z => (S₁.σ z.1 : ℝ) * (S₀.σ z.2 : ℝ)) ((K 1).F (C.cut 1 a), (t', ((K 0).F (C.cut 0 a)).2)) := by
    intro a haV sa t' ht'
    obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5, g6⟩, g7, g8, g9⟩, g10⟩ := (u haV).2
    obtain ⟨haO, has, gV, gs, -⟩ := g1 sa
    obtain ⟨y, rfl⟩ := exists_level_of_smooth has
    have hsc : ∀ b, C.cut b (R.S.A.X.PObj.levelVal 1 y) ∈ R.S.A.X.PObj.smoothSet := fun b => mem_smoothSet_of_isScSmoothOn (C.smooth_cut b) haO has
    choose yb hyb using fun b => exists_level_of_smooth (hsc b)
    have hsb : ∀ b, R.S.A.X.PObj.levelVal 1 (yb b) ∈ R.S.A.X.PObj.smoothSet := fun b => (hyb b).symm ▸ hsc b
    have sb : ∀ b, IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 (yb b)) := fun b => (hyb b).symm ▸ gs b
    obtain ⟨_, L₂, l1, l2, l3, l4⟩ := hs₂ (yb 2) ((hyb 2).symm ▸ u₂ g7.1) (sb 2)
    have hB := g3 sa y yb rfl haO (fun b => (hyb b).symm) has hsb
    rw [← hyb 1, ← hyb 0]
    rw [← hyb 1] at g5 g8
    rw [← hyb 0] at g6 g9
    rw [← hyb 2] at g7
    exact C.tangentWeight_at K hc hc₁ hc₀ h hV₂ hc₂ hS hS₁ hS₀ hS₂ hmp rfl rfl hd (fun b => (hyb b).symm) haO has hsb sa sb hB ⟨(u' haV).1, haV⟩ g4 ⟨(u₁' g5.1).1, g5.1⟩ g5.2 ⟨(u₀' g6.1).1, g6.1⟩ g6.2 ⟨(u₂' g7.1).1, g7.1⟩ g7.2
      (g2 sa y rfl) (fun a' ha' sa' hF => hinj a' (u ha').2.2 _ g10 sa' sa hF) so (fun b => (hyb b).symm ▸ gV b) so₁ so₀ (fun a ha => (u₁' ha).2) (fun a ha => (u₀' ha).2) r₁ r₀ oA₁ oB₁ (fun i t ht t' ht' v hv => (sh₁ i t (sA₁ ht) t' (sA₁ ht') v (sB₁ hv)).1.1) g8.2 oA₀ oB₀
      (fun i t ht t' ht' v hv => sh₀ i t (sA₀ ht) t' (sA₀ ht') v (sB₀ hv)) g9.2 l1 l2 l3 l4 hε hεs ht'
  have hFx : C.F' K (R.S.A.X.PObj.levelVal 1 x) = ((K 1).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 1)), ((K 0).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 0))).2) := by
    rw [← C.cut_x 1, ← C.cut_x 0]; rfl
  have k0 := key _ m hsol _ mA₀
  rw [C.cut_x 1, C.cut_x 0] at k0
  have regx : ∀ i, ((hc i).imageSheet ((S.orient i).restrict hV).tangent).RegularAt ((K 1).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 1)), ((K 0).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 0))).2) := fun i => hFx ▸ r i _ ⟨S.mem_M i, m⟩
  refine ⟨⟨V, V₁, V₀, hV, hV₁, hV₀, c, c₁, c₀, hc, hc₁, hc₀, m, m₁, m₀, fun a ha => (u ha).1, u₁, u₀, u', u₁', u₀', fun a ha => (u ha).2.1.1.2.1.1, fun a ha => (u ha).2.1.1.2.2.1, so, so₁, so₀, regx, fun i => r₁ i _ ⟨S₁.mem_M i, m₁⟩, fun i => r₀ i _ ⟨S₀.mem_M i, m₀⟩, main, main₁, main₀, ?_, k0⟩⟩
  · filter_upwards [(continuous_snd.tendsto _).eventually_mem (oA₀.mem_nhds mA₀)] with y hy hyN
    obtain ⟨i, hi⟩ := mem_iUnion.1 hyN
    obtain ⟨a, haM, hay⟩ := ((hc i).carrier_imageSheet _).subset hi
    obtain ⟨⟨z, g⟩, t⟩ := y
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hay
    obtain rfl : (K 1).F (C.cut 1 a) = z := e1
    obtain rfl : ((K 0).F (C.cut 0 a)).2 = g := e2
    exact key a haM.2 (so i a haM) t hy

end SFT
