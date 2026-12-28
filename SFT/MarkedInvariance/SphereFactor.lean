import SFT.MarkedInvariance.SphereBoxes
import SFT.MarkedInvariance.ShiftInvariance
import SFT.MarkedInvariance.UnionStatements
import SFT.MarkedInvariance.UnionGermWeights
import SFT.MarkedInvariance.ConstantSpheres

/-!
# The sheets at a constant sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.3 and 9.5.

Let the perturbation be `0` on the class of the constant spheres with three marked points, and let `x₂` be an object over such a sphere, `k = dim Q`.

* `PerturbationOver.mem_index_sphere`: `x₂` lies in the part of index `k`.
* **`PerturbationOver.exists_sphere_factor`**: near `x₂` the linearization has one operator, of weight `1`; its kernel is mapped to `ℝᵏ × 0` by the coordinates, with one sign `s = ±1`; and the local integral of a form which is `ϑ` in the coordinates is `s ∫_V ϑ` over the solutions with the value in `V`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

universe u

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}

/-- The sign of a frame of a sheet is determined by the frame. -/
theorem Sheet.IsFrame.sign_unique {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {m l : ℕ} {S : Sheet G m} (hinj : ∀ u ∈ S.dom, Injective (S.dφ u)) {y : G} {v : Fin l → G} {s s' : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) (h : S.IsFrame y v s) (h' : S.IsFrame y v s') : s = s' := by
  obtain ⟨rfl, u, hu, rfl, L, hL, hv⟩ := h
  obtain ⟨hm', u', hu', hy, L', hL', hv'⟩ := h'
  obtain rfl : u' = u := by rw [← S.inv_φ u' hu', hy, S.inv_φ u hu]
  have h1 : L = L' := ContinuousLinearMap.coe_injective ((parBasis m).ext fun i => hinj u' hu ((hv i).symm.trans (hv' i)))
  subst h1
  have h2 : 0 < (s * S.sgn u' * L.det) * (s' * S.sgn u' * L.det) := mul_pos hL hL'
  have h3 : (s * S.sgn u' * L.det) * (s' * S.sgn u' * L.det) = s * s' * (S.sgn u' * L.det) ^ 2 := by ring
  rw [h3] at h2
  have h4 : 0 < s * s' := (pos_iff_pos_of_mul_pos h2).2 (lt_of_le_of_ne (sq_nonneg _) fun h5 => by rw [← h5, mul_zero] at h2; exact lt_irrefl _ h2)
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | rfl | (exfalso; norm_num at h4)

theorem frameSign_eq {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} (g : P.OrTangent) {m : ℕ} (v : Fin m → P.TangentSpace) : frameSign g v = 1 ∨ frameSign g v = -1 := by
  unfold MPolyfold.frameSign; split_ifs <;> simp

/-- The derivative of the parametrization of an image sheet is injective. -/
theorem IsSheetMap.injective_dφ_of_mem {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ} {N : Set X} {c : P.GraphChart m N} {F : X → G} {T : P.TangentSpace → G} (h : IsSheetMap c F T) (g : X → P.OrTangent)
    {u : Par m} (hu : u ∈ (h.imageSheet g).dom) : Injective ((h.imageSheet g).dφ u) := by
  have h1 := h.injective_dφ_imageSheet g (c.q_mem hu)
  rwa [c.coord_q hu] at h1

variable (h : PerturbationOver R 𝒰 Λ) (hz₀ : ZeroOnSpheres (H := H) 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
include h hz₀ hn hR

/-- **An object over a constant sphere lies in the part of index `dim Q`.** -/
theorem PerturbationOver.mem_index_sphere (hk : k = Module.finrank ℝ E) {a : R.S.A.Obj} (ha : IsOneSol R 𝒰 Λ a) (hc : R.g a ∈ classSet δ (blockSphereCls (H := H))) : a ∈ indexClassPart R 𝒰 (blockSphereCls (H := H)) (k : ℕ) := by
  obtain ⟨P, hP⟩ := exists_ncard_eq_three
  obtain ⟨γ, h1, -, h3⟩ := ha
  have hpos := h.modelTheta_pos hn hR h3 h1
  obtain ⟨q, hq⟩ := exists_constClass_of_mem hP hz₀ hn hR (y := a) (show R.g a ∈ 𝒰 ∩ classSet δ _ from ⟨h1 ▸ h3.1, hc⟩) hpos
  have hsol : IsSolutionFor 𝒰 Λ (constSphere (H := H) q hP (δ.δ 0).δ) := h3.iso (buildingClass_eq.1 (h1.symm.trans hq))
  have hdim : (k : ℤ) + 1 = 2 * n := by have := H.dim; omega
  obtain ⟨y, rfl, -⟩ := h.exists_level hR (isTameFredholm_rep hn hR).1 hsol hq
  have h4 := h.mem_indexClassPart_of_solution (hn := hn) (hR := hR) hsol (k := k) (by rw [hdim]; exact hasInd_constSphere q hP δ hn hR) hq
  rwa [cls_constSphere hP q] at h4

variable (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} {x₂ : R.S.A.X.PObj.Level 1} (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₂)
include hs hz

set_option maxHeartbeats 6400000 in
-- the types of the operators and of the image sheets are large
/-- **The sheets at a constant sphere**, with the value of the second part of the coordinates. -/
theorem PerturbationOver.exists_sphere_factor_rest (hx₂ : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x₂)) (hcl : R.g (R.S.A.X.PObj.levelVal 1 x₂) ∈ classSet δ (blockSphereCls (H := H))) {q : Q} (hq : R.g (R.S.A.X.PObj.levelVal 1 x₂) ∈ valueSet δ {q})
    (C : R.S.A.X.OrientedTameStructure (k + 0) ((indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + 0 : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₂))
    {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy} (hC : C.Represents (extT (indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + 0 : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o)))
    (hCm : 0 < k + 0 → ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + 0)).msheets)
    {α : R.S.A.baseEP.X.epForms (k + 0)} {ϑ : Par k → (Par k) [⋀^Fin k]→ₗ[ℝ] ℝ} {β : K.G → K.G [⋀^Fin 0]→ₗ[ℝ] ℝ}
    (hα : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x₂), ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = a → IsOneSol R 𝒰 Λ a → ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support, ∀ v : Fin (k + 0) → R.S.A.X.PObj.tangentFiber y, (∀ i, L (v i) = 0) → α.1 y v = extProd rfl ϑ β (K.F a) fun i => K.T (v i).1)
    (hβ : ∀ v, β (K.F (R.S.A.X.PObj.levelVal 1 x₂)).2 v = 1) :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ ∃ Y, IsOpen Y ∧ R.S.A.X.PObj.levelVal 1 x₂ ∈ Y ∧ Y ⊆ C.U ∩ K.V ∧
      (∀ i, ∀ a ∈ C.M i, a ∈ Y → IsOneSol R 𝒰 Λ a) ∧ (∀ a ∈ Y, IsOneSol R 𝒰 Λ a → (K.F a).2 = (K.F (R.S.A.X.PObj.levelVal 1 x₂)).2) ∧
      (∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y ∈ Y → IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y) → ∃ (hys : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (L : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 y}), (linearization R.F (pullΛ R Λ) y).support = {L} ∧ linearization R.F (pullΛ R Λ) y L = 1 ∧
        (∀ t : Par k, ∃ v : R.S.A.X.PObj.tangentFiber y, L v = 0 ∧ K.T v.1 = (t, 0)) ∧ ∀ v : Fin k → R.S.A.X.PObj.tangentFiber y, (∀ i, L (v i) = 0) → (∀ i, K.T (v i).1 = (parBasis k i, 0)) → frameSign (linOr (isTameFredholm_rep hn hR).1.2 hys (o _ hys) L) (fun i => (v i).1) = s) ∧
      ∃ 𝒜 ∈ 𝓝 q, ∀ V ⊆ 𝒜, @MeasurableSet Q (borel Q) V → IntegrableOn ((Sheet.full k).dens ϑ) ((Sheet.full k).par (valueChart e q₁ '' V)) ∧
        localInteg C α {a ∈ Y | R.g a ∈ valueSet δ V} = s * (Sheet.full k).integ ϑ (valueChart e q₁ '' V) := by
  classical
  let P := R.S.A.X.PObj
  let b := P.levelVal 1 x₂
  have hkE : k = Module.finrank ℝ E := by rw [e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hk : 0 < k := by have := H.dim; omega
  obtain ⟨P₀, hP₀⟩ := exists_ncard_eq_three
  have hbI : b ∈ indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + 0 : ℕ) := h.mem_index_sphere hz₀ hn hR hkE hx₂ hcl
  have hpos : ∀ {a}, IsOneSol R 𝒰 Λ a → 0 < modelTheta R Λ a := fun ⟨γ, h1, _, h3⟩ => h.modelTheta_pos hn hR h3 h1
  obtain ⟨hM, hσ⟩ := sheets_eq hP₀ hz₀ h hn hR hbI (hpos hx₂) C
  obtain ⟨V, hV, c, hc, hbV, hVU, hVK, hVs, hVr, main⟩ := h.exists_sphere_sheets hn hR K hx₂ (p := k + 0) hk C hC (hCm hk) (U := _ ∩ indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + 0 : ℕ)) (inter_mem hα ((h.isOpen_indexClassPart _).mem_nhds hbI))
  let S := fun i => (hc i).imageSheet ((C.orient i).restrict hV).tangent
  have hSc : ∀ i, (S i).carrier = K.F '' (C.M i ∩ V) := fun i => (hc i).carrier_imageSheet _
  have hinj : ∀ i, ∀ u ∈ (S i).dom, Injective ((S i).dφ u) := fun i u hu => (hc i).injective_dφ_of_mem _ hu
  obtain ⟨W₁, hW₁, W₂, hW₂, hsh⟩ := h.hasShiftInvariance hn hR e q₁ q₀ x₂ K _ _ hx₂ C V hV hbV hVK c hc
  let _ : MeasurableSpace (Par k × K.G) := borel _
  have : BorelSpace (Par k × K.G) := ⟨rfl⟩
  have : Finite C.ι := Finite.of_fintype _
  have hreg : ∀ i, (S i).RegularAt ((K.F b).1, (K.F b).2) := fun i => hVr i b ⟨C.mem_M i, hbV⟩
  have h0 : ∀ i, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ A ∈ 𝓝 (K.F b).1, ∃ B ∈ 𝓝 (K.F b).2, (∀ t ∈ A, ∀ g ∈ B, (t, g) ∈ (S i).carrier → g = (K.F b).2) ∧ (∀ t ∈ A, ∀ w : Fin 0 → K.G, (S i).IsFrame (t, (K.F b).2) (Sheet.partFrame w) s) ∧
      ∀ {V' : Set (Par k)} {S' : Set K.G}, V' ⊆ A → S' ⊆ B → (K.F b).2 ∈ S' → MeasurableSet V' → @MeasurableSet K.G (borel K.G) S' → IntegrableOn ((S i).dens (extProd rfl ϑ β)) ((S i).par (V' ×ˢ S')) →
        IntegrableOn ((Sheet.full k).dens ϑ) ((Sheet.full k).par V') ∧ (S i).integ (extProd rfl ϑ β) (V' ×ˢ S') = s * (Sheet.full k).integ ϑ V' := fun i => by
    obtain ⟨s, h1, A, hA, hbA, B, hB, hbB, h2, h3⟩ := Sheet.exists_slice (S i) hW₁ hW₂ (fun t ht t' ht' g hg => hsh i t ht t' ht' g hg) (hinj i) (hreg i)
    obtain ⟨A', hA', B', hB', h4⟩ := Sheet.exists_integ_slice (S i) ((hc i).measSgn_imageSheet _) h1 hA hbA hB hbB h2 h3 (hreg i)
    exact ⟨s, h1, A ∩ A', inter_mem (hA.mem_nhds hbA) hA', B ∩ B', inter_mem (hB.mem_nhds hbB) hB', fun t ht g hg => (h2 t ht.1 g hg.1).1, fun t ht => h3 t ht.1, fun {V' S'} k1 k2 k3 k4 k5 k6 => h4 (k1.trans inter_subset_right) (k2.trans inter_subset_right) k3 k4 k5 hβ k6⟩
  choose s hs1 A hA B hB hcar hfr hint using h0
  obtain ⟨Y, hY, hbY, hYV, hYF, 𝒜, h𝒜, hbox⟩ := K.exists_box hs hz hx₂ hq hV hbV (hVK.trans inter_subset_right) (inter_mem (interior_mem_nhds.2 hW₁) (iInter_mem.2 hA)) (inter_mem (interior_mem_nhds.2 hW₂) (iInter_mem.2 hB))
  obtain ⟨i₀⟩ := nonempty_sheets hσ
  have hall : ∀ a ∈ V, IsOneSol R 𝒰 Λ a → ∀ i, a ∈ C.M i := fun a ha hsa i => by
    rw [hM i]; exact ⟨⟨(hVU ha).2, hpos hsa⟩, (hVK ha).1⟩
  -- the operator at a solution
  have key : ∀ y : P.Level 1, P.levelVal 1 y ∈ Y → IsOneSol R 𝒰 Λ (P.levelVal 1 y) → ∃ (hys : P.levelVal 1 y ∈ P.smoothSet) (L : P.tangentFiber y →ₗ[ℝ] R.S.A.P ⁻¹' {P.levelVal 1 y}), (linearization R.F (pullΛ R Λ) y).support = {L} ∧ linearization R.F (pullΛ R Λ) y L = 1 ∧
      (∀ t : Par k, ∃ v : P.tangentFiber y, L v = 0 ∧ K.T v.1 = (t, 0)) ∧ ∀ v : Fin k → P.tangentFiber y, (∀ i, L (v i) = 0) → (∀ i, K.T (v i).1 = (parBasis k i, 0)) → ∀ i, (frameSign (linOr (isTameFredholm_rep hn hR).1.2 hys (o _ hys) L) (fun i => (v i).1) : ℝ) = s i := fun y hyY hsy => by
    have hyV := hYV hyY
    have hyM := hall _ hyV hsy
    have hys : P.levelVal 1 y ∈ P.smoothSet := (C.isSmoothSubmanifold i₀).subset_smoothSet (hyM i₀)
    obtain ⟨q', hq'⟩ := exists_constClass_of_mem hP₀ hz₀ hn hR (y := P.levelVal 1 y) (hVU hyV).2.1 (hpos hsy)
    have hbr := fun i => h.exists_branch_sheet (hF := (isTameFredholm_rep hn hR).1) (isTameFredholm_rep hn hR).2 (indexClassPart_subset _) hys C hC (hyM i)
    obtain ⟨L, hL, hL1, hL2⟩ := hbr i₀
    have huniq : ∀ L' ∈ (linearization R.F (pullΛ R Λ) y).support, L' = L := fun L' hL' => (eq_of_mem_branches hP₀ hz₀ h.isOpen hn hR hq' hL' hL).2
    have hsup : (linearization R.F (pullΛ R Λ) y).support = {L} := Finset.eq_singleton_iff_unique_mem.2 ⟨hL, huniq⟩
    have hT : ∀ i, linOr (isTameFredholm_rep hn hR).1.2 hys (o _ hys) L = (C.orient i).tangent (P.levelVal 1 y) ∧ P.submanifoldTangent (C.M i) (P.levelVal 1 y) = Subtype.val '' (LinearMap.ker L : Set (P.tangentFiber y)) := fun i => by
      obtain ⟨L', k1, k2, k3⟩ := hbr i
      obtain rfl := huniq L' k1
      exact ⟨k2, k3⟩
    have hTV : ∀ i, P.submanifoldTangent (C.M i ∩ V) (P.levelVal 1 y) = Subtype.val '' (LinearMap.ker L : Set (P.tangentFiber y)) := fun i => (submanifoldTangent_inter_isOpen hV hyV).trans (hT i).2
    have hFy : ∀ i, K.F (P.levelVal 1 y) = ((K.F (P.levelVal 1 y)).1, (K.F b).2) := fun i =>
      Prod.ext rfl (hcar i _ (mem_iInter.1 (hYF _ hyY).1.2 i) _ (mem_iInter.1 (hYF _ hyY).2.2 i) ((hSc i).superset ⟨_, ⟨hyM i, hyV⟩, rfl⟩))
    refine ⟨hys, L, hsup, ?_, fun t => ?_, fun v hv hvT i => ?_⟩
    · obtain ⟨h1, ⟨K'⟩, -⟩ := h.branch_data (hF := (isTameFredholm_rep hn hR).1) (isTameFredholm_rep hn hR).2 (indexClassPart_subset _) hC (hyM i₀)
      have h2 := OrientedTameStructure.sum_sheets_eq (isTameFredholm_rep hn hR).1 (hasScPlusSectionsThrough_rep R) o K' K'.mem_U hys C h1 fun _ => 1
      rw [Finsupp.sum, hsup, Finset.sum_singleton, mul_one, Finset.sum_congr rfl fun i _ => (if_pos (hyM i)).trans (mul_one _), hσ] at h2
      exact_mod_cast h2.symm
    · obtain ⟨u, hu, h1, hd, hct⟩ := hVr i₀ _ ⟨hyM i₀, hyV⟩
      obtain ⟨x, hx⟩ := (S i₀).exists_shift_preimage isOpen_interior isOpen_interior (fun t ht t' ht' g hg => (hsh i₀ t (interior_subset ht) t' (interior_subset ht') g (interior_subset hg)).1.1) (by rw [h1]; exact ⟨(hYF _ hyY).1.1, (hYF _ hyY).2.1⟩) hu hd hct t
      have hu' : u = (c i₀).coord (P.levelVal 1 y) := by
        rw [← (S i₀).inv_φ u hu, ← (S i₀).inv_φ _ ((c i₀).coord_mem_dom ⟨hyM i₀, hyV⟩)]
        exact congrArg (S i₀).inv (h1.trans ((hc i₀).φ_imageSheet _ ⟨hyM i₀, hyV⟩).symm)
      obtain ⟨β', hβ', h2⟩ := ((hc i₀).mem_range_iff _ ⟨hyM i₀, hyV⟩ ((t, 0) : Par k × K.G)).1 ⟨x, by rw [← hu']; exact hx⟩
      obtain ⟨v, hv, rfl⟩ := (hTV i₀).subset hβ'
      exact ⟨v, hv, h2⟩
    · have hli : LinearIndependent ℝ fun i => K.T (v i).1 := by
        rw [show (fun i => K.T (v i).1) = LinearMap.inl ℝ (Par k) K.G ∘ parBasis k from funext hvT]
        exact (parBasis k).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 LinearMap.inl_injective)
      have h1 := (hc i).isFrame_imageSheet ((C.orient i).restrict hV) ⟨hyM i, hyV⟩ (l := k) rfl (v := fun j => (v j).1) (fun j => (hTV i).superset ⟨v j, hv j, rfl⟩) hli
      rw [SubmanifoldOrientation.restrict_tangent _ hV hyV, ← (hT i).1] at h1
      have h2 := hfr i _ (mem_iInter.1 (hYF _ hyY).1.2 i) Fin.elim0
      rw [← hFy i] at h2
      have h3 : (Sheet.partFrame Fin.elim0 : Fin (k + 0) → Par k × K.G) = fun j : Fin k => K.T (v j).1 := funext fun j => (Fin.append_left _ _ j).trans (hvT j).symm
      rw [h3] at h2
      refine Sheet.IsFrame.sign_unique (hinj i) ?_ (hs1 i) h1 h2
      rcases frameSign_eq (linOr (isTameFredholm_rep hn hR).1.2 hys (o _ hys) L) (fun i => (v i).1) with h4 | h4 <;> rw [h4] <;> simp
  obtain ⟨hbs, L₀, -, -, h1, h2⟩ := key x₂ hbY hx₂
  choose v₀ hv₀ hv₀T using fun i => h1 (parBasis k i)
  have h3 := h2 v₀ hv₀ hv₀T
  refine ⟨_, frameSign_eq (linOr (isTameFredholm_rep hn hR).1.2 hbs (o _ hbs) L₀) (fun i => (v₀ i).1), Y, hY, hbY, hYV.trans hVK, fun i a hi ha => hVs i a ⟨hi, hYV ha⟩,
    fun a ha hsa => hcar i₀ _ (mem_iInter.1 (hYF _ ha).1.2 i₀) _ (mem_iInter.1 (hYF _ ha).2.2 i₀) ((hSc i₀).superset ⟨_, ⟨hall _ (hYV ha) hsa i₀, hYV ha⟩, rfl⟩), fun y hyY hsy => ?_, 𝒜, h𝒜, fun V' hV' mV' => ?_⟩
  · obtain ⟨hys, L, k1, k2, k3, k4⟩ := key y hyY hsy
    exact ⟨hys, L, k1, k2, k3, fun v hv hvT => by exact_mod_cast (k4 v hv hvT i₀).trans (h3 i₀).symm⟩
  · obtain ⟨S', b4, b5, b6, b0⟩ := hbox univ (@MeasurableSet.univ _ (borel _))
    obtain ⟨b1, b2, D, b7, b8, b9, b10⟩ := b0 V' hV' mV'
    obtain ⟨m1, m2⟩ := main α (extProd rfl ϑ β) fun y hyV hsy L hL v hv => (hVU hyV).1 y rfl hsy L hL v hv
    have h4 := fun i => hint i (b1.trans (inter_subset_right.trans (iInter_subset _ i))) (b4.trans (inter_subset_right.trans (iInter_subset _ i))) (b6 (mem_univ _)) b2 b5 (m1 i _)
    refine ⟨(h4 i₀).1, ?_⟩
    have h5 : ∀ i, partInteg (A := R.S.A.baseEP) (C.M i) (C.orient i) α x₂ {a ∈ Y | R.g a ∈ valueSet δ V'} = s i₀ * (Sheet.full k).integ ϑ (valueChart e q₁ '' V') := fun i => by
      rw [show s i₀ = s i from (h3 i₀).symm.trans (h3 i), ← (h4 i).2]
      refine Eq.trans ?_ (m2 i D _ b7 b8 (fun a ha => b9 a ha.2) x₂)
      exact partInteg_congr (A := R.S.A.baseEP) (show k + 0 ≠ 0 from hk.ne') _ _ _ _ fun a ha => ((b10 a fun haV => hVs i a ⟨ha, haV⟩).trans ⟨fun k1 => ⟨k1.1, k1.2.1⟩, fun k1 => ⟨k1.1, k1.2, mem_univ _⟩⟩).symm
    unfold localInteg
    rw [Finset.sum_congr rfl fun i _ => congrArg _ (h5 i), ← Finset.sum_mul, h3 i₀]
    have h6 : (∑ i, (C.σ i : ℝ)) = 1 := by exact_mod_cast hσ
    rw [h6, one_mul]

/-- **The sheets at a constant sphere.** -/
theorem PerturbationOver.exists_sphere_factor (hx₂ : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x₂)) (hcl : R.g (R.S.A.X.PObj.levelVal 1 x₂) ∈ classSet δ (blockSphereCls (H := H))) {q : Q} (hq : R.g (R.S.A.X.PObj.levelVal 1 x₂) ∈ valueSet δ {q})
    (C : R.S.A.X.OrientedTameStructure (k + 0) ((indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + 0 : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₂))
    {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy} (hC : C.Represents (extT (indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + 0 : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o)))
    (hCm : 0 < k + 0 → ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + 0)).msheets)
    {α : R.S.A.baseEP.X.epForms (k + 0)} {ϑ : Par k → (Par k) [⋀^Fin k]→ₗ[ℝ] ℝ} {β : K.G → K.G [⋀^Fin 0]→ₗ[ℝ] ℝ}
    (hα : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x₂), ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = a → IsOneSol R 𝒰 Λ a → ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support, ∀ v : Fin (k + 0) → R.S.A.X.PObj.tangentFiber y, (∀ i, L (v i) = 0) → α.1 y v = extProd rfl ϑ β (K.F a) fun i => K.T (v i).1)
    (hβ : ∀ v, β (K.F (R.S.A.X.PObj.levelVal 1 x₂)).2 v = 1) :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ ∃ Y, IsOpen Y ∧ R.S.A.X.PObj.levelVal 1 x₂ ∈ Y ∧ Y ⊆ C.U ∩ K.V ∧
      (∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y ∈ Y → IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y) → ∃ (hys : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (L : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 y}), (linearization R.F (pullΛ R Λ) y).support = {L} ∧ linearization R.F (pullΛ R Λ) y L = 1 ∧
        (∀ t : Par k, ∃ v : R.S.A.X.PObj.tangentFiber y, L v = 0 ∧ K.T v.1 = (t, 0)) ∧ ∀ v : Fin k → R.S.A.X.PObj.tangentFiber y, (∀ i, L (v i) = 0) → (∀ i, K.T (v i).1 = (parBasis k i, 0)) → frameSign (linOr (isTameFredholm_rep hn hR).1.2 hys (o _ hys) L) (fun i => (v i).1) = s) ∧
      ∃ 𝒜 ∈ 𝓝 q, ∀ V ⊆ 𝒜, @MeasurableSet Q (borel Q) V → IntegrableOn ((Sheet.full k).dens ϑ) ((Sheet.full k).par (valueChart e q₁ '' V)) ∧
        localInteg C α {a ∈ Y | R.g a ∈ valueSet δ V} = s * (Sheet.full k).integ ϑ (valueChart e q₁ '' V) := by
  obtain ⟨s, h1, Y, h2, h3, h4, -, -, h5⟩ := h.exists_sphere_factor_rest hz₀ hn hR hs hz K hx₂ hcl hq C hC hCm hα hβ
  exact ⟨s, h1, Y, h2, h3, h4, h5⟩

end SFT
