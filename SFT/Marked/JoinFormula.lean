import SFT.Marked.BranchNull
import SFT.Marked.OppositeBoundary
import SFT.Marked.CentreSigns
import SFT.Marked.FaceValue
import SFT.Invariance.DecoWeights

/-!
# The boundary measure near one joined solution, for all ends of the floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 15.4 and 18.4.

The class of `join v u M` has good ends and no odd orbit twice at the ends of one sign, so that its solutions have an orientation for each choice of the order of the ends. The ends of `v` and `u` which are joined may lie over bad orbits, and odd orbits may occur several times there. At the floors the orientations are `chartOr`, for decorations which fit to `M`.

* `IsListOrientation.orComp_eq`: over the part of a class two orientations which belong to lists of ends differ by one sign, the product of the signs `endSign` of the two lists.
* `PerturbationOver.isBranchProduct_orComp`: the product relation of the branches at the boundary for another orientation at `x`.
* `PerturbationOver.exists_borel_bdPart_floorPairSet`: near `join v u M` the buildings joined from curves in Borel sets are a Borel set of the boundary.
* **`PerturbationOver.exists_formMeasure_join`**: the boundary measure of a form near `join v u M`, if the form is a sum of products of forms on the two floors.
* **`PerturbationOver.exists_faceMeasure_join`**: the boundary measure of `Ω_w` near `join v u M` is `1/#Aut` times the sign `(-1)^{ind u} · endSign · geomSign` times the sum over the distributions of the marked points of the products of the integrals over the sheets at the floors.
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
open SFT.Fredholm (Ambient)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i))

/-! ## 1. Two orientations which belong to lists of ends -/

variable {hn hR}

theorem perm_of_map_some {l l' : List (Good H)} (h : ((l.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = (l'.map fun g => some g.1 : List (OrbitsStar H))) : l.Perm l' :=
  (List.map_perm_map_iff fun _ _ h => Subtype.ext (Option.some.inj h)).1 (Multiset.coe_eq_coe.1 h)

/-- **Two orientations over the part of a class, for two lists of its ends, differ by one sign.** -/
theorem IsListOrientation.orComp_eq (hN : H.IsNondegenerate) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {a : BClass H} {k : ℤ} {LN LP N P : List (Good H)} {o o' : PtOrientation R hn hR}
    (hl : a.HasEndLists 𝔉.orbPar (N.map fun g => some g.1) (P.map fun g => some g.1)) (hl' : a.HasEndLists 𝔉.orbPar (LN.map fun g => some g.1) (LP.map fun g => some g.1))
    (ho : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a k) (N.map fun g => some g.1) (P.map fun g => some g.1) o) (ho' : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a k) (LN.map fun g => some g.1) (LP.map fun g => some g.1) o')
    {y : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ indexClassPart R 𝒰 a k) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) :
    orComp (o _ hs) (o' _ hs) = ClassIntegrals.endSign (vars hN 𝔉.orbPar) LN LP * ClassIntegrals.endSign (vars hN 𝔉.orbPar) N P := by
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 y)
  obtain ⟨e, he⟩ := exists_numDeco_lists 𝔉 hl hy T
  have h1 : repOr hn hR 𝔉 y T e.toDeco hs = o _ hs := ho T T.mem hy hs e.toDeco.num he
  rw [← h1]
  exact orComp_repOr_lists hn hR 𝔉 hs hN ho' hy e.toDeco he.1 he.2 (perm_of_map_some (hl.eqN.symm.trans hl'.eqN)) (perm_of_map_some (hl.eqP.symm.trans hl'.eqP))
    (ClassIntegrals.endSign_ne_zero_of_oddOnce hN (hl.eqN ▸ hl.goodN.2) (hl.eqP ▸ hl.goodP.2))

variable (hn hR)

namespace PerturbationOver

/-! ## 2. The relation for another orientation at `x` -/

include h in
/-- **The product relation at a point of the face, for another orientation at this point.** -/
theorem isBranchProduct_orComp {a : BClass H} {V : Set R.S.A.Obj} (hV : V ⊆ classPart R 𝒰 a) {o o' : PtOrientation R hn hR} {m : ℕ} {x₁ : R.S.A.Obj} (C : R.S.A.X.OrientedTameStructure (m + 1) (V.indicator (modelTheta R Λ)) x₁)
    (hC : C.Represents (extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o'))) {y yu yv : R.S.A.X.PObj.Level 1} (hyC : R.S.A.X.PObj.levelVal 1 y ∈ C.U) (hyV : R.S.A.X.PObj.levelVal 1 y ∈ V)
    (hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 y))) (hd : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 y) = 1) {hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet} {hsu : R.S.A.X.PObj.levelVal 1 yu ∈ R.S.A.X.PObj.smoothSet} {hsv : R.S.A.X.PObj.levelVal 1 yv ∈ R.S.A.X.PObj.smoothSet}
    {τ₀ : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yu} {τ₁ : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yv} {ou : Orx R.F (isTameFredholm_rep hn hR).1.2 _ hsu} {ov : Orx R.F (isTameFredholm_rep hn hR).1.2 _ hsv} {s : ℚ}
    (hB : IsBranchProduct (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) τ₀ τ₁ (o _ hs) ou ov s) : IsBranchProduct (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) τ₀ τ₁ (o' _ hs) ou ov (orComp (o _ hs) (o' _ hs) * s) := by
  by_cases he : o _ hs = o' _ hs
  · rw [← he, show orComp (o _ hs) (o _ hs) = 1 from if_pos rfl, one_mul]
    exact hB
  · have hF := (isTameFredholm_rep hn hR).1
    have hsupp : R.S.A.X.PObj.levelVal 1 y ∈ EpGroupoid.supp (V.indicator (modelTheta R Λ)) := by
      change (0 : ℚ) < V.indicator (modelTheta R Λ) _
      rw [indicator_of_mem hyV]
      change (0 : ℚ) < ((pullΛ R Λ (R.F _) : ℚ≥0) : ℚ)
      exact_mod_cast hpos
    obtain ⟨i₀, hi₀⟩ := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure hyC).1 hsupp
    obtain ⟨-, ⟨K⟩, h3⟩ := h.branch_data (hF := hF) (isTameFredholm_rep hn hR).2 hV hC hi₀
    rw [show orComp (o _ hs) (o' _ hs) = -1 from if_neg he, neg_one_mul]
    exact hB.opposite (hasScPlusSectionsThrough_rep R) hd (fun L hL => by
      have h4 := linOr_carrier_of_isReducedOnto (hF := hF) hs K K.mem_U h3 (hasScPlusSectionsThrough_rep R) (o _ hs) hL
      exact ⟨h4.1, h4.2.2 hd⟩) fun hc => he hc.symm

/-! ## 3. The measure -/

include h hn hR in
/-- **The buildings joined from Borel sets `K`, `K'` form a Borel set of the boundary near a solution `join v u M`.** -/
theorem exists_borel_bdPart_floorPairSet {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (b : BClass H) (m : ℕ) :
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W₁ ∧ ∀ W ⊆ W₁, IsOpen W → ∀ K K' : Set (BldSpace δ), MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
      MeasurableSet[borel (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ))] (bdPart R 𝒰 Λ b m (W ∩ floorPairSet K K')) := by
  obtain ⟨N₀, Φ, ⟨𝒜⟩⟩ := exists_ambient_some (J := J)
  obtain ⟨x₀, hx₀⟩ := surjective_g R (buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
  obtain ⟨x, rfl, -⟩ := h.exists_level hR (isTameFredholm_rep hn hR).1 hα hx₀
  obtain ⟨𝒥, _, T, xb, Tb, 𝔤, e, S, hS, O₀, bv, bu, -, -, hO₀, -, hbv, hbu, -⟩ := h.exists_faceGerm_branches hn hR 𝒜 hv hu M nv nu hα hsp hx₀
  obtain ⟨O, hO', hfs⟩ := hO₀.exists_floorSplitAt hsp rfl hx₀
  obtain ⟨W₁, h1, h2, h3⟩ := h.measurableSet_borel_bdPart_floorPairSet hn hR hS hO' hfs hx₀ rfl hbv hbu (b := b) m
  exact ⟨W₁, h1, hx₀ ▸ h2, h3⟩

open Classical in
set_option maxHeartbeats 12800000 in
-- the statement has the families of sheets at the two floors
include h in
/-- **The boundary measure of a form `θ` near the solution `join v u M`, for all ends of the floors.** Let the class `b` of `join v u M` have good ends, with no odd orbit twice at the ends of one sign. There are objects `xu`, `xv` over `u`, `v` with charts, and for all decorations of `v` and `u` which fit to `M` there are isomorphisms `fv`, `fu` onto the buildings over `xv`, `xu`, with the following property for all forms `θ` of degree `p + q` which are `∑ l, c l • cut_u^*θu l ∧ cut_v^*θv l` on the faces.
Let the solutions near `u` and `v` have the dimensions `p` and `q`, and take branching structures at `xu`, `xv` for the orientations `chartOr` of the decorations. Then for all small open `W ∋ [join v u M]` the boundary measure of `θ` on the part over the buildings in `W` which are joined from Borel sets `K`, `K'` near `[v]`, `[u]` is `1/#Aut(join v u M)` times
`(-1)^{ind u} · endSign · geomSign` times the sum of the products of the integrals of `θu l` and `θv l` over the sheets at the floors, with the coefficients `c l`; `endSign` belongs to the chosen order of the ends of `b`. -/
theorem exists_formMeasure_join {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hN : H.IsNondegenerate) {L : Multiset (OrbitsStar H) → List (Good H)} (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
    {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {b : BClass H} (hbe : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls = b)
    (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) :
    ∃ (xu xv : R.S.A.X.PObj.Level 1) (Tu : ChartTriv R (R.S.A.X.PObj.levelVal 1 xu)) (Tv : ChartTriv R (R.S.A.X.PObj.levelVal 1 xv)), R.g (R.S.A.X.PObj.levelVal 1 xu) = buildingClass δ u ∧ R.g (R.S.A.X.PObj.levelVal 1 xv) = buildingClass δ v ∧
      ∀ (dv : Deco 𝔉.basePoint v) (du : Deco 𝔉.basePoint u), Fits M dv du → ∃ (fv : Building.Iso v (Tv.bld (R.S.A.X.PObj.levelVal 1 xv))) (fu : Building.Iso u (Tu.bld (R.S.A.X.PObj.levelVal 1 xu))),
      ∀ {m : ℕ} (hm : 0 < m) {p q : ℕ} (hpq : p + q = m) (_ : HasInd R u ((p : ℤ) + 1)) (_ : HasInd R v ((q : ℤ) + 1)) {κ : Type} [Fintype κ] {θ : EpForm R m} {cf : κ → ℝ} {θu : κ → EpForm R p} {θv : κ → EpForm R q} (_ : SplitsOnFaces R (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) hpq θ cf θu θv)
      (Cu : R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 u.cls p).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 xu)) (_ : 0 < p → ∀ i, Cu.M i ∈ (R.S.A.baseEP.epFormsInftyEval p).msheets)
      (_ : Cu.Represents (extT (indexClassPart R 𝒰 u.cls p) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (chartOr hn hR 𝔉 Tu Tu.mem (du.map fu)))))
      (Cv : R.S.A.X.OrientedTameStructure q ((indexClassPart R 𝒰 v.cls q).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 xv)) (_ : 0 < q → ∀ i, Cv.M i ∈ (R.S.A.baseEP.epFormsInftyEval q).msheets)
      (_ : Cv.Represents (extT (indexClassPart R 𝒰 v.cls q) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (chartOr hn hR 𝔉 Tv Tv.mem (dv.map fv))))),
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W₁ ∧ ∀ W ⊆ W₁, IsOpen W → buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W →
      ∃ D ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ D' ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ D, ∀ K' ⊆ D', MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        MeasurableSet[R.S.A.baseEP.bdSigma (m) (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ b (m) (W ∩ floorPairSet K K')) ∧
        formMeasureOver h 𝒪 b eN eP hm θ (bdPart R 𝒰 Λ b (m) (W ∩ floorPairSet K K')) =
          (wt (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) : ℝ) * (((((-1) ^ (p + 1) * (ClassIntegrals.endSign (vars hN 𝔉.orbPar) (L b.1.2.2.1) (L b.1.2.2.2) * geomSign (par := 𝔉.orbPar) hN M dv du) : ℚ)) : ℝ) * ∑ l, cf l * (floorValue (hn := hn) (hR := hR) Λ (chartOr hn hR 𝔉 Tu Tu.mem (du.map fu)) Cu (θu l) K' * floorValue (hn := hn) (hR := hR) Λ (chartOr hn hR 𝔉 Tv Tv.mem (dv.map fv)) Cv (θv l) K)) := by
  subst hbe
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨N₀, Φ, ⟨𝒜⟩⟩ := exists_ambient_some (J := J)
  have hfl := hsp.self.solution_iff.1 hα
  have su : IsSolutionFor 𝒰 Λ u := (hfl.2 1 le_rfl).iso (floorBlock_join_upp hv hu M nu)
  have sv : IsSolutionFor 𝒰 Λ v := (hfl.2 0 (Nat.zero_le _)).iso (floorBlock_join_low hv hu M nv)
  obtain ⟨x₀, hx₀⟩ := surjective_g R (buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
  obtain ⟨x, rfl, -⟩ := h.exists_level hR hF hα hx₀
  obtain ⟨𝒥, _, T, xb, Tb, 𝔤, e, S, hS, O₀, bv, bu, -, -, hO₀, hsep, hbv, hbu, hg, hT, hV, hVb, hcar⟩ := h.exists_faceGerm_branches hn hR 𝒜 hv hu M nv nu hα hsp hx₀
  obtain ⟨O, hO', hfs⟩ := hO₀.exists_floorSplitAt hsp rfl hx₀
  have hgu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ u := (buildingClass_bld (Tb bu) (Tb bu).mem).symm.trans (buildingClass_eq.2 ⟨hg.isou.some.symm⟩)
  have hgv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ v := (buildingClass_bld (Tb bv) (Tb bv).mem).symm.trans (buildingClass_eq.2 ⟨hg.isov.some.symm⟩)
  refine ⟨xb bu, xb bv, Tb bu, Tb bv, hgu, hgv, fun dv du hd => ?_⟩
  obtain ⟨fv, fu, hc⟩ := hcar hd
  refine ⟨fv, fu, fun {m} hm p q hpq hiu hiv κ _ θ cf θu θv hθ Cu hCus hCu Cv hCvs hCv => ?_⟩
  -- the index of the joined solution
  have hij : HasInd R (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (((m + 1 : ℕ) : ℤ) + 1) := by
    obtain ⟨i, hi, -⟩ := h.existsUnique_ind hR hF hα
    have h1 := hasInd_floors hn hR hfl.1 hi (j := fun m : Fin (1 + 1) => if m.1 = 0 then (q : ℤ) + 1 else (p : ℤ) + 1) (fun m => by
      have hm2 : m.1 = 0 ∨ m.1 = 1 := by have h3 : m.1 < 1 + 1 := m.2; omega
      obtain ⟨m, hm'⟩ := m
      obtain rfl | rfl := hm2
      · exact hiv.congr ⟨(floorBlock_join_low hv hu M nv).some.symm⟩
      · exact hiu.congr ⟨(floorBlock_join_upp hv hu M nu).some.symm⟩)
    have h2 : (((m + 1 : ℕ) : ℤ) + 1) = i := by
      rw [h1]
      refine Eq.trans ?_ (Fin.sum_univ_two (fun m : Fin (1 + 1) => if m.1 = 0 then (q : ℤ) + 1 else (p : ℤ) + 1)).symm
      simp only [Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false, ← hpq]
      push_cast; ring
    rw [h2]; exact hi
  have hxb := h.mem_indexClassPart_of_solution hn hR hα hij hx₀
  have hxu := h.mem_indexClassPart_of_solution hn hR su hiu hgu
  have hxv := h.mem_indexClassPart_of_solution hn hR sv hiv hgv
  -- the words of the free ends
  have hcls := inv_join_eq hv hu M dv du
  have cN : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.1.2.2.1 = (((freeNeg M du).map u.data.orbit ++ dv.N.map v.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H)) := congrArg (fun t => t.2.1) hcls
  have cP : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.1.2.2.2 = ((du.P.map u.data.orbit ++ (freePos M dv).map v.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H)) := congrArg (fun t => t.2.2) hcls
  have key : ∀ {l : List u.dom.S} {l' : List v.dom.S}, AllGood ((l.map u.data.orbit ++ l'.map v.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H)) → l.map u.data.orbit ++ l'.map v.data.orbit = (goodWord u l ++ goodWord v l').map fun g => some g.1 := fun {l l'} hg => by
    rw [List.map_append, ← map_orbit_goodWord fun z hz => hg _ (Multiset.mem_coe.2 (List.mem_append_left _ (List.mem_map_of_mem hz))), ← map_orbit_goodWord fun z hz => hg _ (Multiset.mem_coe.2 (List.mem_append_right _ (List.mem_map_of_mem hz)))]
  have kN := key (cN ▸ eN.1)
  have kP := key (cP ▸ eP.1)
  obtain ⟨o, -, ho⟩ := h.exists_orientation_lists hn hR 𝔉 (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls (m + 1 : ℕ) eN eP ((freeNeg M du).map u.data.orbit ++ dv.N.map v.data.orbit) (du.P.map u.data.orbit ++ (freePos M dv).map v.data.orbit)
  have hO := 𝒪.isOr (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls (m + 1) eN eP
  have hor : ∀ {y : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ indexClassPart R 𝒰 (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls (m + 1 : ℕ)) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet), orComp (o _ hs) (𝒪.o (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls (m + 1) _ hs) =
      ClassIntegrals.endSign (vars hN 𝔉.orbPar) (L (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.1.2.2.1) (L (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.1.2.2.2) * ClassIntegrals.endSign (vars hN 𝔉.orbPar) (goodWord u (freeNeg M du) ++ goodWord v dv.N) (goodWord u du.P ++ goodWord v (freePos M dv)) := fun hy hs =>
    IsListOrientation.orComp_eq hN ⟨eN, eP, cN.trans (congrArg _ kN), cP.trans (congrArg _ kP)⟩ ⟨eN, eP, (hL _ eN.1).symm, (hL _ eP.1).symm⟩ (kN ▸ kP ▸ ho) (𝒪.lists (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls (m + 1) eN eP) hy hs
  obtain ⟨C, hC⟩ := (h.tameOrientedOver_of_orientation (hF := hF) (hft := hft) (hsec := hasScPlusSectionsThrough_rep R) subset_rfl hO).exists_represents (R.S.A.X.PObj.levelVal 1 x) (by
    have h3 := (h.exists_level hR hF hα hx₀).choose_spec.2.2.1
    change (0 : ℚ) < (indexClassPart R 𝒰 _ (m + 1 : ℕ)).indicator (modelTheta R Λ) _
    rw [indicator_of_mem hxb]
    change (0 : ℚ) < ((pullΛ R Λ (R.F _) : ℚ≥0) : ℚ)
    exact_mod_cast h3)
  obtain ⟨Z₀, hZ, hP⟩ := h.eventually_isBranchProduct_null hn hR 𝔉 𝒜 nu hα hsp hx₀ hS hO' hbv hbu hV hVb hc (indexClassPart_subset _) (h.isOpen_indexClassPart _) hxb ho (k := p + 1) (by exact_mod_cast hiu) C hC
  let c : ℚ := ClassIntegrals.endSign (vars hN 𝔉.orbPar) (L (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.1.2.2.1) (L (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.1.2.2.2) * ClassIntegrals.endSign (vars hN 𝔉.orbPar) (goodWord u (freeNeg M du) ++ goodWord v dv.N) (goodWord u du.P ++ goodWord v (freePos M dv))
  have hsm := (h.exists_level hR hF hα hx₀).choose_spec.2.1
  have hc1 : c = 1 ∨ c = -1 := by
    rw [show c = _ from (hor hxb hsm).symm, orComp]
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  have hsc : (-1) ^ (p + 1) * (ClassIntegrals.endSign (vars hN 𝔉.orbPar) (L (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.1.2.2.1) (L (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.1.2.2.2) * geomSign (par := 𝔉.orbPar) hN M dv du) = c * ((-1) ^ (p + 1) * faceSign M dv du 𝔉.orbPar) := by
    unfold geomSign c; ring
  have hs1 : c * ((-1) ^ (p + 1) * faceSign M dv du 𝔉.orbPar) = 1 ∨ c * ((-1) ^ (p + 1) * faceSign M dv du 𝔉.orbPar) = -1 := by
    rcases hc1 with h1 | h1 <;> rcases neg_one_pow_mul_faceSign_eq_one_or M dv du 𝔉.orbPar (p + 1) with h2 | h2 <;> rw [h1, h2] <;> norm_num
  rw [hsc]
  exact h.boundaryMeasure_form_eq hn hR hα hsp hx₀ hS hO' hfs hsep hg hbv hbu hT hs1 (Z₀ := Z₀) (by
    filter_upwards [hP, (h.isOpen_indexClassPart _).mem_nhds hxb, C.isOpen_U.mem_nhds C.mem_U] with a h1 haV haC hda hpos y yu yv hy hyS hyu hyv k1 k2 k3
    obtain ⟨s', hs', hsZ, hB⟩ := h1 hda hpos y yu yv hy hyS hyu hyv k1 k2 k3
    subst hy
    have hB' := h.isBranchProduct_orComp hn hR (indexClassPart_subset _) C hC haC haV hpos hda hB
    rw [hor haV k1] at hB'
    exact ⟨c * s', hs'.imp (congrArg _) fun h => (congrArg _ h).trans (mul_neg _ _), fun hz => congrArg _ (hsZ hz), hB'⟩)
    hpq hm (hθ hS hx₀ hO' hbv hbu) hO hxb hxu hxv C hZ hC Cu hCus hCu Cv hCvs hCv

open Classical in
set_option maxHeartbeats 12800000 in
-- the statement has the families of sheets at the two floors
include h in
/-- **The boundary measure of `Ω_w` near the solution `join v u M`, for all ends of the floors.** Let the class `b` of `join v u M` have good ends, with no odd orbit twice at the ends of one sign. There are objects `xu`, `xv` over `u`, `v` with charts, and for all decorations of `v` and `u` which fit to `M` there are isomorphisms `fv`, `fu` onto the buildings over `xv`, `xu`, with the following property for all words `w`.
Let the solutions near `u` and `v` have the dimensions `p` and `q`, with `p + q = deg w`, and take branching structures at `xu`, `xv` for the orientations `chartOr` of the decorations. Then for all small open `W ∋ [join v u M]` the boundary measure of `Ω_w` on the part over the buildings in `W` which are joined from Borel sets `K`, `K'` near `[v]`, `[u]` is `1/#Aut(join v u M)` times
`(-1)^{ind u} · endSign · geomSign` times the sum of the products of the integrals over the sheets at the floors; `endSign` belongs to the chosen order of the ends of `b`. -/
theorem exists_faceMeasure_join {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hN : H.IsNondegenerate) {L : Multiset (OrbitsStar H) → List (Good H)} (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
    {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {b : BClass H} (hbe : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls = b)
    (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) :
    ∃ (xu xv : R.S.A.X.PObj.Level 1) (Tu : ChartTriv R (R.S.A.X.PObj.levelVal 1 xu)) (Tv : ChartTriv R (R.S.A.X.PObj.levelVal 1 xv)), R.g (R.S.A.X.PObj.levelVal 1 xu) = buildingClass δ u ∧ R.g (R.S.A.X.PObj.levelVal 1 xv) = buildingClass δ v ∧
      ∀ (dv : Deco 𝔉.basePoint v) (du : Deco 𝔉.basePoint u), Fits M dv du → ∃ (fv : Building.Iso v (Tv.bld (R.S.A.X.PObj.levelVal 1 xv))) (fu : Building.Iso u (Tu.bld (R.S.A.X.PObj.levelVal 1 xu))),
      ∀ (w : List τ) (hm : 0 < wordDeg d w) {p q : ℕ} (_ : p + q = wordDeg d w) (_ : HasInd R u ((p : ℤ) + 1)) (_ : HasInd R v ((q : ℤ) + 1))
      (Cu : R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 u.cls p).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 xu)) (_ : 0 < p → ∀ i, Cu.M i ∈ (R.S.A.baseEP.epFormsInftyEval p).msheets)
      (_ : Cu.Represents (extT (indexClassPart R 𝒰 u.cls p) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (chartOr hn hR 𝔉 Tu Tu.mem (du.map fu)))))
      (Cv : R.S.A.X.OrientedTameStructure q ((indexClassPart R 𝒰 v.cls q).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 xv)) (_ : 0 < q → ∀ i, Cv.M i ∈ (R.S.A.baseEP.epFormsInftyEval q).msheets)
      (_ : Cv.Represents (extT (indexClassPart R 𝒰 v.cls q) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (chartOr hn hR 𝔉 Tv Tv.mem (dv.map fv))))),
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W₁ ∧ ∀ W ⊆ W₁, IsOpen W → buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W →
      ∃ D ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ D' ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ D, ∀ K' ⊆ D', MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        MeasurableSet[R.S.A.baseEP.bdSigma (wordDeg d w) (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ b (wordDeg d w) (W ∩ floorPairSet K K')) ∧
        faceMeasureOver 𝒪 Θ hΘ h b eN eP w hm (bdPart R 𝒰 Λ b (wordDeg d w) (W ∩ floorPairSet K K')) =
          (wt (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) : ℝ) * (((((-1) ^ (p + 1) * (ClassIntegrals.endSign (vars hN 𝔉.orbPar) (L b.1.2.2.1) (L b.1.2.2.2) * geomSign (par := 𝔉.orbPar) hN M dv du) : ℚ)) : ℝ) * ∑ I : Finset (Fin w.length), if hI : wordDeg d (Weyl.restrictWord w Iᶜ) = p ∧ wordDeg d (Weyl.restrictWord w I) = q then
            (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour I) * (floorValue (hn := hn) (hR := hR) Λ (chartOr hn hR 𝔉 Tu Tu.mem (du.map fu)) Cu (castForm hI.1 (evalEp Θ hΘ (Weyl.restrictWord w Iᶜ))) K' * floorValue (hn := hn) (hR := hR) Λ (chartOr hn hR 𝔉 Tv Tv.mem (dv.map fv)) Cv (castForm hI.2 (evalEp Θ hΘ (Weyl.restrictWord w I))) K) else 0) := by
  obtain ⟨xu, xv, Tu, Tv, gu, gv, key⟩ := h.exists_formMeasure_join hn hR hN hL 𝒪 hv hu M nv nu hα hsp hbe eN eP
  refine ⟨xu, xv, Tu, Tv, gu, gv, fun dv du hd => ?_⟩
  obtain ⟨fv, fu, key⟩ := key dv du hd
  refine ⟨fv, fu, fun w hm p q hpq hiu hiv Cu hCus hCu Cv hCvs hCv => ?_⟩
  obtain ⟨W₁, o1, m1, hW⟩ := key hm hpq hiu hiv (splitsOnFaces_evalEp Θ hΘ rfl w hpq) Cu hCus hCu Cv hCvs hCv
  refine ⟨W₁, o1, m1, fun W hW₁ oW mW => ?_⟩
  obtain ⟨D, hD, D', hD', hK⟩ := hW W hW₁ oW mW
  refine ⟨D, hD, D', hD', fun K k1 K' k2 k3 k4 => ⟨(hK K k1 K' k2 k3 k4).1, (hK K k1 K' k2 k3 k4).2.trans ?_⟩⟩
  exact (congrArg (fun t : ℝ => (wt (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) : ℝ) * (((((-1) ^ (p + 1) * (ClassIntegrals.endSign (vars hN 𝔉.orbPar) (L b.1.2.2.1) (L b.1.2.2.2) * geomSign (par := 𝔉.orbPar) hN M dv du) : ℚ)) : ℝ) * t)) (sum_dite_eq_subtype (P := fun I : Finset (Fin w.length) => wordDeg d (Weyl.restrictWord w Iᶜ) = p ∧ wordDeg d (Weyl.restrictWord w I) = q) fun I hI =>
    (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour I) * (floorValue (hn := hn) (hR := hR) Λ (chartOr hn hR 𝔉 Tu Tu.mem (du.map fu)) Cu (castForm hI.1 (evalEp Θ hΘ (Weyl.restrictWord w Iᶜ))) K' * floorValue (hn := hn) (hR := hR) Λ (chartOr hn hR 𝔉 Tv Tv.mem (dv.map fv)) Cv (castForm hI.2 (evalEp Θ hΘ (Weyl.restrictWord w I))) K))).symm

end PerturbationOver

end SFT
