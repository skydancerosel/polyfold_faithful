import SFT.Marked.FaceFloors
import SFT.Marked.InteriorMeasure

/-!
# The product formula for the integrals over the boundary sheets near one solution with two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), §§9.3, 9.5 and 15.4.

Let `x` lie over a solution `join v u M`, with the curve `v` on the lower floor and `u` on the upper floor.

* `PerturbationOver.exists_floors`: a solution near `x` with two floors lies over a building with the floors `cut_v(y)`, `cut_u(y)`, which are solutions.
* **`PerturbationOver.exists_face_formula`**: let the weighted oriented branches at the solutions of the face near `x` be the products of those at the two floors, up to the sign `s`. If `ω = ∑ₗ cₗ cut_u^*αₗ ∧ cut_v^*βₗ` on the boundary sheets, then for all small open sets `W ∋ [x]` and all Borel sets `K`, `K'` of classes near `[v]`, `[u]` the integral of `ω` over the parts of the boundary sheets which lie over
  the buildings in `W` joined from `K` and `K'` is `s ∑ₗ cₗ (∫_{K'} αₗ)(∫_K βₗ)`. The dimension of the solutions at one of the floors may be `0`. No isotropy groups occur.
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

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  {ι : Type} [Fintype ι] {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {xb : 𝒥 → R.S.A.X.PObj.Level 1}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} {S : ScOperator 𝔤.c.φ.model.E 𝔤.V} {O : Set R.S.A.Obj} {bv bu : 𝒥}

/-- **The buildings over `y` split at their floors**, if they have two floors. -/
def FloorSplitAt (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (y : R.S.A.Obj) : Prop := ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.data.top = 1 → IsFloorSplit 𝒰 Λ γ

theorem SplitsAtFloors.eventually_floorSplitAt {α : Building H 3 (δ.δ 0).δ} (hsp : SplitsAtFloors 𝒰 Λ α) (ht : α.data.top = 1) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) : ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), FloorSplitAt R 𝒰 Λ y := by
  filter_upwards [hsp.eventually hx] with y hy γ hγ h1 using hy γ hγ (h1.trans ht.symm)

/-- The cut maps can be restricted to a neighbourhood over which the buildings split at their floors. -/
theorem CutsOn.exists_floorSplitAt {α : Building H 3 (δ.δ 0).δ} {e : 𝒥 ≃ Fin (α.data.top + 1)} (hO : CutsOn 𝔤 S α e O) (hsp : SplitsAtFloors 𝒰 Λ α) (ht : α.data.top = 1) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    ∃ O' : Set R.S.A.Obj, CutsOn 𝔤 S α e O' ∧ ∀ y ∈ O', FloorSplitAt R 𝒰 Λ y := by
  obtain ⟨D, h1, h2, h3⟩ := _root_.mem_nhds_iff.1 (inter_mem (hO.isOpen.mem_nhds hO.mem) (hsp.eventually_floorSplitAt ht hx))
  exact ⟨D, ⟨h2, h3, fun y hy => hO.subset (h1 hy).1, fun y hy => hO.top_eq y (h1 hy).1, fun y hy => hO.floor y (h1 hy).1⟩, fun y hy => (h1 hy).2⟩

namespace PerturbationOver

section Floors

variable {α : Building H 3 (δ.δ 0).δ} {e : 𝒥 ≃ Fin (α.data.top + 1)}

include h hn hR in
/-- **The solutions of the face near `x`** have two floors, which are solutions over the images under the cut maps. -/
theorem exists_floors (hO : CutsOn 𝔤 S α e O) (hfs : ∀ y ∈ O, FloorSplitAt R 𝒰 Λ y) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1) {a : BClass H} {y : R.S.A.Obj} (hy : y ∈ O) (hd : R.S.A.X.PObj.degIndex y = 1)
    (ha : y ∈ classPart R 𝒰 a) (hpos : 0 < modelTheta R Λ y) :
    ∃ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ ∧ γ.cls = a ∧ IsSolutionFor 𝒰 Λ γ ∧ ∃ (h0 : 0 ≤ γ.data.top) (h1 : 1 ≤ γ.data.top), γ.data.top = 1 ∧ R.g (𝔤.cut S bv y) = buildingClass δ (γ.floorBlock h0) ∧ R.g (𝔤.cut S bu y) = buildingClass δ (γ.floorBlock h1) ∧
      IsSolutionFor 𝒰 Λ (γ.floorBlock h0) ∧ IsSolutionFor 𝒰 Λ (γ.floorBlock h1) := by
  obtain ⟨γ, h1, h2, h3⟩ := exists_solution_of_mem hn hR ha hpos
  have hdx : R.S.A.X.PObj.degIndex y = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) := hd.trans ((degIndex_eq_top hx).trans ht).symm
  have h4 : γ.data.top = 1 := (hO.top_eq y hy hdx γ h1).trans ht
  have h5 := ((hfs y hy γ h1 h4).solution_iff.1 h3).2
  have key : ∀ (i : ℕ) (b : 𝒥), (e b).1 = i → ∀ hi : i ≤ γ.data.top, R.g (𝔤.cut S b y) = buildingClass δ (γ.floorBlock hi) := by
    rintro i b rfl hi
    exact hO.floor y hy hdx γ h1 b hi
  exact ⟨γ, h1, h2, h3, Nat.zero_le _, h4.ge, h4, key 0 bv hbv _, key 1 bu hbu _, h5 _ _, h5 _ _⟩

include h hn hR in
/-- **The solutions of the face near `x` with floors in `K` and `K'`** are those whose images under the cut maps lie over `K` and `K'`. -/
theorem mem_floorPairSet_iff (hO : CutsOn 𝔤 S α e O) (hfs : ∀ y ∈ O, FloorSplitAt R 𝒰 Λ y) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1) {a : BClass H} {y : R.S.A.Obj} (hy : y ∈ O)
    (hd : R.S.A.X.PObj.degIndex y = 1) (ha : y ∈ classPart R 𝒰 a) (hpos : 0 < modelTheta R Λ y) {K K' : Set (BldSpace δ)} :
    R.g y ∈ floorPairSet K K' ↔ R.g (𝔤.cut S bu y) ∈ K' ∧ R.g (𝔤.cut S bv y) ∈ K := by
  obtain ⟨γ, h1, h2, h3, h0, h1', h4, h5, h6, -, -⟩ := h.exists_floors hn hR hO hfs hx ht hbv hbu hy hd ha hpos
  constructor
  · rintro ⟨γ', k1, -, k3, k4, k5⟩
    obtain ⟨f⟩ := buildingClass_eq.1 (h1.symm.trans k1)
    rw [h5, h6, buildingClass_eq.2 (nonempty_iso_floorBlock_of_iso f h0 (Nat.zero_le _)), buildingClass_eq.2 (nonempty_iso_floorBlock_of_iso f h1' k3.ge)]
    exact ⟨k5 _, k4 _⟩
  · rintro ⟨k1, k2⟩
    rw [h6] at k1
    rw [h5] at k2
    exact ⟨γ, h1, stdCyl_iff.2 ((hfs y hy γ h1 h4).solution_iff.1 h3).1, h4, fun _ => k2, fun _ => k1⟩

end Floors

variable {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {e : 𝒥 ≃ Fin ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top + 1)}
  {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))}

set_option maxHeartbeats 12800000 in
-- the statement has the data of a germ at `x` and three families of sheets
include h in
/-- **The product formula near one solution with two floors.** -/
theorem exists_face_formula (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {b : BClass H}
    (hS : 𝔤.IsCut S) (hO : CutsOn 𝔤 S (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) e O) (hfs : ∀ y ∈ O, FloorSplitAt R 𝒰 Λ y) (hsep : SeparatesFloors T 𝔤) (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1)
    (hT : ∃ N, IsTangentProduct R.F (pullΛ R Λ) x (fun _ => pullΛ R Λ) xb N fun b => (tangentMapOnCLM (hS.isScSmoothOn_cut b) (𝔤.mem_cutDom S) (VarGerm.cut_center b) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb b)))
    {o ou ov : PtOrientation R hn hR} {s : ℚ} (hs : s = 1 ∨ s = -1) {Z₀ : Set R.S.A.Obj}
    (hprod : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.degIndex a = 1 → 0 < pullΛ R Λ (R.F a) → ∀ (y yu yv : R.S.A.X.PObj.Level 1) (_ : R.S.A.X.PObj.levelVal 1 y = a) (hyS : R.S.A.X.PObj.levelVal 1 y ∈ 𝔤.cutDom S)
      (hyu : 𝔤.cut S bu (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yu) (hyv : 𝔤.cut S bv (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yv) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hsu : R.S.A.X.PObj.levelVal 1 yu ∈ R.S.A.X.PObj.smoothSet)
      (hsv : R.S.A.X.PObj.levelVal 1 yv ∈ R.S.A.X.PObj.smoothSet), ∃ s' : ℚ, (s' = s ∨ s' = -s) ∧ (a ∉ Z₀ → s' = s) ∧ IsBranchProduct (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) (tangentMapOnCLM (hS.isScSmoothOn_cut bu) hyS hyu : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yu)
        (tangentMapOnCLM (hS.isScSmoothOn_cut bv) hyS hyv : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yv) (o _ hs) (ou _ hsu) (ov _ hsv) s')
    {m p q : ℕ} (hpq : p + q = m) (hm : 0 < m) (ho : IsOrOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) o)
    (hxb : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 b (m + 1 : ℕ)) (hxu : R.S.A.X.PObj.levelVal 1 (xb bu) ∈ indexClassPart R 𝒰 u.cls p) (hxv : R.S.A.X.PObj.levelVal 1 (xb bv) ∈ indexClassPart R 𝒰 v.cls q)
    (C : R.S.A.X.OrientedTameStructure (m + 1) ((indexClassPart R 𝒰 b (m + 1 : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x))
    (hZ₀ : ∃ D ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ i, ∀ V : Set R.S.A.Obj, IsOpen V → V ⊆ D → ∀ c : R.S.A.X.PObj.GraphChart m (C.boundarySheet i ∩ V), MeasureTheory.volume {t ∈ c.dom | c.q t ∈ Z₀} = 0)
    (hC : C.Represents (extT (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o)))
    (Cu : R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 u.cls p).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 (xb bu))) (hCus : 0 < p → ∀ i, Cu.M i ∈ (R.S.A.baseEP.epFormsInftyEval p).msheets)
    (hCu : Cu.Represents (extT (indexClassPart R 𝒰 u.cls p) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) ou)))
    (Cv : R.S.A.X.OrientedTameStructure q ((indexClassPart R 𝒰 v.cls q).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 (xb bv))) (hCvs : 0 < q → ∀ i, Cv.M i ∈ (R.S.A.baseEP.epFormsInftyEval q).msheets)
    (hCv : Cv.Represents (extT (indexClassPart R 𝒰 v.cls q) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) ov)))
    {O₄ : Set R.S.A.Obj} (hO₄ : O₄ ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x)) :
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ R.g (R.S.A.X.PObj.levelVal 1 x) ∈ W₁ ∧ ∀ W ⊆ W₁, IsOpen W → R.g (R.S.A.X.PObj.levelVal 1 x) ∈ W →
      ∃ D ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ D' ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ D, ∀ K' ⊆ D', MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        ∀ (r : Type) [Fintype r] (c : r → ℝ) (α : r → EpForm R p) (β : r → EpForm R q) (η : EpForm R m),
          (∀ i, ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y ∈ C.boundarySheet i → ∀ hy : R.S.A.X.PObj.levelVal 1 y ∈ O, R.S.A.X.PObj.levelVal 1 y ∈ O₄ → ∀ w : Fin m → R.S.A.X.PObj.tangentFiber y, (∀ l, (w l).1 ∈ R.S.A.X.PObj.submanifoldTangent (C.boundarySheet i) (R.S.A.X.PObj.levelVal 1 y)) →
            η.1 y w = ∑ l, c l * ((altWedge (pullOn (hS.isScSmoothOn_cut bu) (α l).1 y (hO.subset hy)) (pullOn (hS.isScSmoothOn_cut bv) (β l).1 y (hO.subset hy))).domDomCongr (finCongr hpq)) w) →
          ∑ i, (C.σ i : ℝ) * (R.S.A.baseEP.epFormsInftyEval m).msInteg (R.S.A.baseEP.epFormsInftyOf m 0 η) (C.boundarySheet i) (C.boundaryOrient i).tangent {y ∈ C.boundarySheet i | R.g y ∈ W ∩ floorPairSet K K'} =
            (s : ℝ) * ∑ l, c l * (floorValue Λ ou Cu (α l) K' * floorValue Λ ov Cv (β l) K) := by
  classical
  subst hpq
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hsec := hasScPlusSectionsThrough_rep R
  have hdx : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1 := degIndex_eq_top hx
  have hposs : ∀ {y : R.S.A.Obj} {β : Building H 3 (δ.δ 0).δ}, IsSolutionFor 𝒰 Λ β → R.g y = buildingClass δ β → 0 < modelTheta R Λ y := fun h1 h2 => by
    have h3 := (h.exists_level hR hF h1 h2).choose_spec.2.2.1
    change (0 : ℚ) < ((pullΛ R Λ (R.F _) : ℚ≥0) : ℚ)
    exact_mod_cast h3
  have hposx := hposs hα hx
  have hsmo : ∀ {y : R.S.A.Obj} {β : Building H 3 (δ.δ 0).δ}, IsSolutionFor 𝒰 Λ β → R.g y = buildingClass δ β → y ∈ R.S.A.X.PObj.smoothSet := fun h1 h2 => (h.exists_level hR hF h1 h2).choose_spec.2.1
  have hxs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet := hsmo hα hx
  have hgu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ u := (buildingClass_bld (Tb bu) (Tb bu).mem).symm.trans (buildingClass_eq.2 ⟨hg.isou.some.symm⟩)
  have hgv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ v := (buildingClass_bld (Tb bv) (Tb bv).mem).symm.trans (buildingClass_eq.2 ⟨hg.isov.some.symm⟩)
  have hfl := hsp.self.solution_iff.1 hα
  have su : IsSolutionFor 𝒰 Λ u := (hfl.2 1 le_rfl).iso (floorBlock_join_upp hv hu M hg.nu)
  have sv : IsSolutionFor 𝒰 Λ v := (hfl.2 0 (Nat.zero_le _)).iso (floorBlock_join_low hv hu M hg.nv)
  have hind : ∀ {W : Set R.S.A.Obj} {y : R.S.A.Obj}, y ∈ W → 0 < modelTheta R Λ y → 0 < W.indicator (modelTheta R Λ) y := fun h1 h2 => by rwa [indicator_of_mem h1]
  have sup : ∀ {W : Set R.S.A.Obj} {y : R.S.A.Obj}, 0 < W.indicator (modelTheta R Λ) y → y ∈ W ∧ 0 < modelTheta R Λ y := fun {W y} h1 => by
    have h2 : y ∈ W := by_contra fun h3 => by rw [indicator_of_notMem h3] at h1; exact lt_irrefl _ h1
    exact ⟨h2, by rwa [indicator_of_mem h2] at h1⟩
  -- the points of the boundary sheets
  have hbd : ∀ {i} {y : R.S.A.Obj}, y ∈ C.boundarySheet i → R.S.A.X.PObj.degIndex y = 1 ∧ y ∈ indexClassPart R 𝒰 b (p + q + 1 : ℕ) ∧ 0 < modelTheta R Λ y ∧ y ∈ C.M i := fun {i y} hy => by
    have h1 := C.boundarySheet_subset i hy
    have h2 := sup ((LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure (C.subset_U i h1)).2 ⟨i, h1⟩)
    exact ⟨EP.IsTransversal.degIndex_eq_one R.S.A.baseEP (isTransversal h (hF := hF) (hft := hft) (hsec := hsec) (o := o) (indexClassPart_subset _)) hC hy, h2.1, h2.2, h1⟩
  obtain ⟨i₀, hi₀⟩ := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure C.mem_U).1 (hind hxb hposx)
  have : Nonempty C.ι := ⟨i₀⟩
  have hxB : ∀ i, R.S.A.X.PObj.levelVal 1 x ∈ C.boundarySheet i := fun i => by
    obtain ⟨h1, ⟨k⟩, h3⟩ := h.branch_data (hF := hF) hft (indexClassPart_subset _) hC (C.mem_M i)
    exact (OrientedTameStructure.mem_boundarySheet_iff hF hsec o k k.mem_U hxs C h1 fun L hL => (linOr_carrier_of_isReducedOnto (hF := hF) hxs k k.mem_U h3 hsec _ hL).2.2 hdx).2 (C.mem_M i)
  have hBm : ∀ i, C.boundarySheet i ∈ (R.S.A.baseEP.epFormsInftyEval (p + q)).msheets := fun i => by
    have h1 := h.tameOrientedOver_of_orientation (hF := hF) (hft := hft) (hsec := hsec) subset_rfl ho
    have hc := h.isCompact_support_index hR hF hft (a := b) ((p + q + 1 : ℕ) : ℤ)
    exact EP.boundarySheet_mem_msheets_of_loc R.S.A.baseEP hm (h1.isBranched hc) (h1.isCompactBranched hc) h1.exists_represents C i ⟨_, hxB i⟩
  -- the two cut maps
  have hf₀ := hS.isScSmoothOn_cut bu
  have hf₁ := hS.isScSmoothOn_cut bv
  have hdom := (𝔤.isOpen_cutDom S).mem_nhds (𝔤.mem_cutDom S)
  have nh₀ : ∀ {D : Set R.S.A.Obj}, D ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 (xb bu)) → ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), 𝔤.cut S bu a ∈ D := fun hD => (hf₀.continuousOn.continuousAt hdom).eventually_mem (by rw [VarGerm.cut_center]; exact hD)
  have nh₁ : ∀ {D : Set R.S.A.Obj}, D ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 (xb bv)) → ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), 𝔤.cut S bv a ∈ D := fun hD => (hf₁.continuousOn.continuousAt hdom).eventually_mem (by rw [VarGerm.cut_center]; exact hD)
  have hO₃ : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), a ∈ O ∧ 𝔤.cut S bu a ∈ Cu.U ∩ indexClassPart R 𝒰 u.cls p ∧ 𝔤.cut S bv a ∈ Cv.U ∩ indexClassPart R 𝒰 v.cls q ∧ a ∈ O₄ :=
    Filter.Eventually.and (hO.isOpen.mem_nhds hO.mem) ((nh₀ ((Cu.isOpen_U.inter (h.isOpen_indexClassPart _)).mem_nhds ⟨Cu.mem_U, hxu⟩)).and ((nh₁ ((Cv.isOpen_U.inter (h.isOpen_indexClassPart _)).mem_nhds ⟨Cv.mem_U, hxv⟩)).and hO₄))
  have hsplit : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), a ∈ ⋃ i, C.boundarySheet i → ∃ s' : ℚ, (s' = s ∨ s' = -s) ∧ (a ∉ Z₀ → s' = s) ∧ SheetSplit (pullΛ R Λ) hF.2 o ou ov hf₀ hf₁ C.boundaryOrient C.σ Cu.orient Cu.σ Cv.orient Cv.σ s' a := by
    filter_upwards [hO₃, hprod] with a ⟨haO, hau, hav, _⟩ hp ha
    obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    obtain ⟨hd, haW, hap, haM⟩ := hbd hi
    obtain ⟨γ, hγ, -, sγ, h0, h1, -, g0, g1, s0, s1⟩ := h.exists_floors hn hR hO hfs hx rfl hbv hbu haO hd haW.1 hap
    obtain ⟨y, hy, hys, hyp, -⟩ := h.exists_level hR hF sγ hγ
    obtain ⟨yu, hyu, hyus, -⟩ := h.exists_level hR hF s1 g1
    obtain ⟨yv, hyv, hyvs, -⟩ := h.exists_level hR hF s0 g0
    subst hy
    rw [← hyu] at hau hyus
    rw [← hyv] at hav hyvs
    obtain ⟨s', hs', hsZ, hB⟩ := hp hd hyp y yu yv rfl (hO.subset haO) hyu.symm hyv.symm hys hyus hyvs
    refine ⟨s', hs', hsZ, y, yu, yv, rfl, hO.subset haO, hyu.symm, hyv.symm, hys, hyus, hyvs, hB, fun F => ?_, fun F => ?_, fun F => ?_⟩
    · obtain ⟨k1, ⟨k⟩, k3⟩ := h.branch_data (hF := hF) hft (indexClassPart_subset _) hC haM
      exact (Finset.sum_congr rfl fun _ _ => by congr).trans (OrientedTameStructure.sum_boundarySheets_eq hF hsec o k k.mem_U hys C k1 (fun L hL => (linOr_carrier_of_isReducedOnto (hF := hF) hys k k.mem_U k3 hsec _ hL).2.2 hd) F)
    · obtain ⟨j, hj⟩ := (LocalBranchingStructure.mem_supp_iff Cu.toLocalBranchingStructure hau.1).1 (hind hau.2 (hposs s1 (hyu ▸ g1)))
      obtain ⟨k1, ⟨k⟩, -⟩ := h.branch_data (hF := hF) hft (indexClassPart_subset _) hCu hj
      exact (Finset.sum_congr rfl fun _ _ => by congr).trans (OrientedTameStructure.sum_sheets_eq hF hsec ou k k.mem_U hyus Cu k1 F)
    · obtain ⟨j, hj⟩ := (LocalBranchingStructure.mem_supp_iff Cv.toLocalBranchingStructure hav.1).1 (hind hav.2 (hposs s0 (hyv ▸ g0)))
      obtain ⟨k1, ⟨k⟩, -⟩ := h.branch_data (hF := hF) hft (indexClassPart_subset _) hCv hj
      exact (Finset.sum_congr rfl fun _ _ => by congr).trans (OrientedTameStructure.sum_sheets_eq hF hsec ov k k.mem_U hyvs Cv k1 F)
  -- the tangent vectors at `x`
  have hred : ∀ i, ∀ α ∈ R.S.A.X.PObj.submanifoldTangent (C.boundarySheet i) (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.IsReducedVec (R.S.A.X.PObj.levelVal 1 x) α := fun i α hα => by
    obtain ⟨L, -, -, -, h5⟩ := h.exists_branch_boundarySheet (hF := hF) hft (indexClassPart_subset _) hxs C hC (hxB i)
    obtain ⟨α', h6, rfl⟩ := h5.subset hα
    exact mem_redFiber.1 h6.2
  have hinjT : ∀ i, ∀ α ∈ R.S.A.X.PObj.submanifoldTangent (C.boundarySheet i) (R.S.A.X.PObj.levelVal 1 x), ∀ β ∈ R.S.A.X.PObj.submanifoldTangent (C.boundarySheet i) (R.S.A.X.PObj.levelVal 1 x), tangentMapOn hf₀ α = tangentMapOn hf₀ β → tangentMapOn hf₁ α = tangentMapOn hf₁ β → α = β := fun i α hα β hβ h1 h2 => by
    obtain ⟨L, hL, -, -, h5⟩ := h.exists_branch_boundarySheet (hF := hF) hft (indexClassPart_subset _) hxs C hC (hxB i)
    obtain ⟨α', h6, rfl⟩ := h5.subset hα
    obtain ⟨β', h7, rfl⟩ := h5.subset hβ
    obtain ⟨N, hN⟩ := hT
    obtain ⟨Lb, -, k, hk⟩ := hN.exists_equiv hL
    have h8 : (⟨α', h6⟩ : ↥(LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber x)) = ⟨β', h7⟩ := k.injective (funext fun b' => Subtype.ext (by
      rw [hk, hk]
      rcases hg.all b' with rfl | rfl
      · exact Subtype.ext ((tangentMapOnCLM_apply _ _ _ _).trans (h1.trans (tangentMapOnCLM_apply _ _ _ _).symm))
      · exact Subtype.ext ((tangentMapOnCLM_apply _ _ _ _).trans (h2.trans (tangentMapOnCLM_apply _ _ _ _).symm))))
    exact congrArg (fun t => t.1.1) h8
  have hdu : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 (xb bu)) = 0 := (degIndex_eq_top hgu).trans hu
  have hdv : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 (xb bv)) = 0 := (degIndex_eq_top hgv).trans hv
  have hinj : ∃ O' ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), InjOn (fun a => (𝔤.cut S bu a, 𝔤.cut S bv a)) (O' ∩ ⋃ i, C.boundarySheet i) := by
    obtain ⟨O', h1, h2⟩ := h.exists_injOn_cut_join hR hF.1.1.1 hα hsp hx hg hS hsep
    refine ⟨O', h1, h2.mono fun a ⟨h3, h4⟩ => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h4
    obtain ⟨hd, -, hap, -⟩ := hbd hi
    exact ⟨h3, hd, by have h5 : (0 : ℚ) < ((pullΛ R Λ (R.F a) : ℚ≥0) : ℚ) := hap; exact_mod_cast h5⟩
  obtain ⟨V, hVO, hV₃, hV, hxV, hshr, V₀, hV₀, V₁, hV₁, key⟩ := exists_germ_formula (A := R.S.A) (Λ := pullΛ R Λ) (hf := hF.2) hf₀ hf₁ (𝔤.mem_cutDom S) (VarGerm.cut_center bu) (VarGerm.cut_center bv)
    (fun i => C.isSubmanifoldOfDim_boundarySheet i) hBm C.boundaryOrient C.σ_pos Cu.isSubmanifoldOfDim hCus Cu.orient Cu.σ_pos Cv.isSubmanifoldOfDim hCvs Cv.orient Cv.σ_pos hxB Cu.mem_M Cv.mem_M hred
    (fun j α hα => isReducedVec_of_degIndex_eq_zero (isTame_rep R) (hsmo su hgu) hdu hα.1) (fun j α hα => isReducedVec_of_degIndex_eq_zero (isTame_rep R) (hsmo sv hgv) hdv hα.1) hinjT hinj hm
    (s := s) (by rcases hs with rfl | rfl <;> simp) hZ₀ hsplit hO₃
  -- small sets of classes
  have hV₂ : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), a ∈ V := hV.mem_nhds hxV
  obtain ⟨W₁, hW₁, hxW₁, hW₁'⟩ := exists_nhds_class C.rep hV₂
  refine ⟨W₁, hW₁, hxW₁, fun W hWW hW hxW => ?_⟩
  obtain ⟨B₀, hB₀, B₁, hB₁, hB⟩ := hshr (R.g ⁻¹' W) ((continuous_g R).continuousAt.preimage_mem_nhds (hW.mem_nhds hxW))
  obtain ⟨F₀, hF₀, hxF₀, hF₀'⟩ := exists_nhds_class Cu.rep (inter_mem hV₀ hB₀)
  obtain ⟨F₁, hF₁, hxF₁, hF₁'⟩ := exists_nhds_class Cv.rep (inter_mem hV₁ hB₁)
  rw [hgu] at hxF₀
  rw [hgv] at hxF₁
  refine ⟨F₁ ∩ classSet δ v.cls, (hF₁.inter (isClopen_classSet _).2).mem_nhds ⟨hxF₁, mem_classSet_iff.2 rfl⟩, F₀ ∩ classSet δ u.cls, (hF₀.inter (isClopen_classSet _).2).mem_nhds ⟨hxF₀, mem_classSet_iff.2 rfl⟩, fun K hK K' hK' mK mK' r _ c α β η hη => ?_⟩
  have sK₀ : Cu.U ∩ R.g ⁻¹' K' ⊆ V₀ ∩ B₀ := fun y hy => hF₀' y (Cu.U_eq ▸ hy.1) (hK' hy.2).1
  have sK₁ : Cv.U ∩ R.g ⁻¹' K ⊆ V₁ ∩ B₁ := fun y hy => hF₁' y (Cv.U_eq ▸ hy.1) (hK hy.2).1
  have mg : @Measurable _ _ (borel R.S.A.Obj) (borel (BldSpace δ)) R.g := (continuous_g R).borel_measurable
  have mO : ∀ {D : Set R.S.A.Obj}, IsOpen D → MeasurableSet[borel R.S.A.Obj] D := fun hD => MeasurableSpace.measurableSet_generateFrom hD
  have key' := (key (Cu.U ∩ R.g ⁻¹' K') (sK₀.trans inter_subset_left) (Cv.U ∩ R.g ⁻¹' K) (sK₁.trans inter_subset_left) (@MeasurableSet.inter _ (borel R.S.A.Obj) _ _ (mO Cu.isOpen_U) (mg mK')) (@MeasurableSet.inter _ (borel R.S.A.Obj) _ _ (mO Cv.isOpen_U) (mg mK))).2 r c α β η
    fun i y hy hyV w hw => hη i y hy (hV₃ hyV).1 (hV₃ hyV).2.2.2 w hw
  have hset : ∀ i, {y ∈ C.boundarySheet i | R.g y ∈ W ∩ floorPairSet K K'} = {a ∈ C.boundarySheet i | a ∈ V ∧ 𝔤.cut S bu a ∈ Cu.U ∩ R.g ⁻¹' K' ∧ 𝔤.cut S bv a ∈ Cv.U ∩ R.g ⁻¹' K} := fun i => by
    have h1 : ∀ y ∈ C.boundarySheet i, y ∈ V → (R.g y ∈ floorPairSet K K' ↔ R.g (𝔤.cut S bu y) ∈ K' ∧ R.g (𝔤.cut S bv y) ∈ K) := fun y hy hyV => by
      obtain ⟨hd, haW, hap, -⟩ := hbd hy
      exact h.mem_floorPairSet_iff hn hR hO hfs hx rfl hbv hbu (hV₃ hyV).1 hd haW.1 hap
    ext y
    refine and_congr_right fun hy => ⟨fun ⟨h2, h3⟩ => ?_, fun ⟨h2, h3, h4⟩ => ?_⟩
    · have hyV : y ∈ V := hW₁' y (C.U_eq ▸ C.subset_U i (hbd hy).2.2.2) (hWW h2)
      obtain ⟨h4, h5⟩ := (h1 y hy hyV).1 h3
      exact ⟨hyV, ⟨(hV₃ hyV).2.1.1, h4⟩, (hV₃ hyV).2.2.1.1, h5⟩
    · exact ⟨hB i y ⟨hy, h2⟩ (sK₀ h3).2 (sK₁ h4).2, (h1 y hy h2).2 ⟨h3.2, h4.2⟩⟩
  simp only [hset]
  refine key'.trans (congrArg _ (Finset.sum_congr rfl fun l _ => congrArg _ (congrArg₂ (· * ·) ?_ ?_)))
  · exact h.sum_partInteg_eq (indexClassPart_subset _) Cu hCu (hind hxu (hposs su hgu)) (α l) fun y hy => ⟨fun h1 => h1.2, fun h1 => ⟨hy, h1⟩⟩
  · exact h.sum_partInteg_eq (indexClassPart_subset _) Cv hCv (hind hxv (hposs sv hgv)) (β l) fun y hy => ⟨fun h1 => h1.2, fun h1 => ⟨hy, h1⟩⟩

end PerturbationOver

end SFT
