import SFT.Marked.FaceCount
import SFT.Marked.FaceNull
import SFT.Marked.PartValue

/-!
# The product formula at a face, near a pair of solutions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorems 9.5.1, 9.5.4 and 15.4.1.

* `ConsistentPerturbation.partMeasure`: the measure which a form `η` of degree `m` gives on the solutions of index `m` in a class; for `m = 0` a finite sum of point masses. `partMeasure_univ`: its value on the whole space is `partValue`.
* `ClassOrientations`: orientations over all classes with good ends, for chosen lists of the ends; `classMeasure`: the measure of `Ω_w` on the class `a`, `0` if `a` does not occur as a floor.
* `joinSet`: the buildings which are joined from two sets of curves; `faceMeasure`: the boundary measure of `Ω_w`.
* **`LocalProduct`**: near each pair of interior solutions `(v, u)` the boundary measure on the joined buildings is the sum over the distributions of the marked points and over the matchings of the products of the two measures. This is a statement about one face; here it is only defined.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ) {a : BClass H} {m : ℕ} {o : PtOrientation R hn hR}

/-- The signed measure of a form of degree `m > 0` on the solutions of index `m` in the class `a`. -/
def partSigned (hm : 0 < m) (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (η : EpForm R m) :=
  branchedMeasure ((R.S.A.baseEP.epFormsInftyEval m).sheetIntegration hm)
    ((h.tameOrientedOver_of_orientation subset_rfl ho).isBranched (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 m))
    ((h.tameOrientedOver_of_orientation subset_rfl ho).isCompactBranched (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 m))
    (h.tameOrientedOver_of_orientation subset_rfl ho).isOrientation
    (FormEval.hcov_of_tameOpen (FormEval.tameOpen _) (h.tameOrientedOver_of_orientation subset_rfl ho).exists_represents) (R.S.A.baseEP.epFormsInftyOf m 0 η)

/-- **The measure of a form of degree `m` on the solutions of index `m` in the class `a`**, for a set `K` of buildings. For `m = 0` it is a finite sum of point masses. -/
def partMeasure (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (η : EpForm R m) (K : Set (BldSpace δ)) : ℝ :=
  if hm : 0 < m then h.partSigned hm ho η {q | R.S.γ q.1 ∈ K}
  else ∑ᶠ z ∈ {z ∈ oneSolutions R 𝒰 Λ a | buildingClass δ z.out ∈ K}, (wt z.out : ℝ) * bldValue Λ o η z.out

theorem partMeasure_univ (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (η : EpForm R m) : h.partMeasure ho η univ = h.partValue ho η := by
  unfold partMeasure partValue
  split_ifs with hm
  · rfl
  · exact finsum_mem_congr (Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩) fun _ _ => rfl

end PerturbationOver

/-- The measure `PerturbationOver.partMeasure` for a consistent perturbation. -/
abbrev ConsistentPerturbation.partMeasure (h : ConsistentPerturbation R 𝒰 Λ) {a : BClass H} {m : ℕ} {o : PtOrientation R hn hR} (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (η : EpForm R m) (K : Set (BldSpace δ)) : ℝ := h.over.partMeasure ho η K

theorem ConsistentPerturbation.partMeasure_univ (h : ConsistentPerturbation R 𝒰 Λ) {a : BClass H} {m : ℕ} {o : PtOrientation R hn hR} (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (η : EpForm R m) : h.partMeasure ho η univ = h.partValue ho η := h.over.partMeasure_univ ho η

/-- **The orientations for chosen lists of the ends**, over the parts of all classes with good ends. -/
structure ClassOrientations (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (L : Multiset (OrbitsStar H) → List (Good H)) where
  o : BClass H → ℕ → PtOrientation R hn hR
  isOr : ∀ (a : BClass H) (m : ℕ), GoodEnds 𝔉.orbPar a.1.2.2.1 → GoodEnds 𝔉.orbPar a.1.2.2.2 → IsOrOver (indexClassPart R 𝒰 a m) (o a m)
  lists : ∀ (a : BClass H) (m : ℕ), GoodEnds 𝔉.orbPar a.1.2.2.1 → GoodEnds 𝔉.orbPar a.1.2.2.2 →
    IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a m) ((L a.1.2.2.1).map fun g => some g.1) ((L a.1.2.2.2).map fun g => some g.1) (o a m)

/-- The classes which occur as floors: connected, with good ends and without a repeated odd orbit at one sign, with `r` marked points. -/
def IsFloorClass (par : orbits H → ZMod 2) (a : BClass H) (r : ℕ) : Prop := a.IsConn ∧ a.1.2.1 = r ∧ GoodEnds par a.1.2.2.1 ∧ GoodEnds par a.1.2.2.2

section Face

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (h : ConsistentPerturbation R 𝒰 Λ) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i))

open Classical in
/-- **The measure of `Ω_w` on the solutions in the class `a`**; `0` if `a` does not occur as a floor. -/
def classMeasure (a : BClass H) (w : List τ) (K : Set (BldSpace δ)) : ℝ :=
  if ha : IsFloorClass 𝔉.orbPar a w.length then h.partMeasure (𝒪.isOr a (wordDeg d w) ha.2.2.1 ha.2.2.2) ⟨evalForm R Θ w, evalForm_mem_epForms R Θ hΘ w⟩ K else 0

/-- **The buildings joined from `v` in the class `a` with `[v] ∈ K` and `u` in the class `a'` with `[u] ∈ K'`**, `v` below `u`. -/
def joinSet (a a' : BClass H) (K K' : Set (BldSpace δ)) : Set (BldSpace δ) :=
  {z | ∃ v u α : Building H 3 (δ.δ 0).δ, z = buildingClass δ α ∧ v.data.top = 0 ∧ u.data.top = 0 ∧ v.cls = a ∧ u.cls = a' ∧ buildingClass δ v ∈ K ∧ buildingClass δ u ∈ K' ∧ IsJoin le_rfl (δ.δ 0).pos v u α}

/-- **The boundary measure of `Ω_w`** on the solutions of the class `b` of index `1 + deg w`. -/
def faceMeasure (b : BClass H) (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) (w : List τ) (hm : 0 < wordDeg d w) :
    @SignedMeasure (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)) (R.S.A.baseEP.bdSigma (wordDeg d w) (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)) :=
  h.boundaryMeasure hm subset_rfl (𝒪.isOr b _ eN eP) (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 _) (evalClass R Θ hΘ w)

/-- The boundary measure of `Ω_w` on the solutions of the class `b` of index `1 + deg w`, for a perturbation over an open set. -/
def faceMeasureOver (h : PerturbationOver R 𝒰 Λ) (b : BClass H) (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) (w : List τ) (hm : 0 < wordDeg d w) :
    @SignedMeasure (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)) (R.S.A.baseEP.bdSigma (wordDeg d w) (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)) :=
  h.boundaryMeasure hm subset_rfl (𝒪.isOr b _ eN eP) (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 _) (evalClass R Θ hΘ w)

/-- **The buildings with two floors `v`, `u` with `[v] ∈ K` and `[u] ∈ K'`**, `v` below `u`. The floors are taken without their trivial cylinders, and they need not be connected. -/
def floorPairSet (K K' : Set (BldSpace δ)) : Set (BldSpace δ) :=
  {z | ∃ α : Building H 3 (δ.δ 0).δ, z = buildingClass δ α ∧ StdCyl α ∧ α.data.top = 1 ∧ (∀ h0 : 0 ≤ α.data.top, buildingClass δ (α.floorBlock h0) ∈ K) ∧ ∀ h1 : 1 ≤ α.data.top, buildingClass δ (α.floorBlock h1) ∈ K'}

/-- The part of the boundary over a set of buildings. -/
def bdPart (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (b : BClass H) (m : ℕ) (Z : Set (BldSpace δ)) : Set (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)) := {q | R.S.γ q.1 ∈ Z}

variable {hN : H.IsNondegenerate} {odd : τ → Prop}

open Classical in
/-- **The product formula at the face `({a}, {a'})` of the class `b`, near each pair of interior solutions.** The number `e` is the same for all faces of `b`; it is the sign which belongs to the order of the ends of `b`, up to the convention for the boundary. The class `b` is connected, so that the two curves are joined along at least one end. -/
def LocalProduct (I : ClassIntegrals hN 𝔉.orbPar odd ℝ) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 I.L) (b : BClass H) (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) (w : List τ) (hm : 0 < wordDeg d w) (e : ℝ) (a a' : BClass H) : Prop :=
  b.IsConn → ∀ v₀ u₀ : Building H 3 (δ.δ 0).δ, v₀.data.top = 0 → u₀.data.top = 0 → v₀.cls = a → u₀.cls = a' → a.IsConn → a'.IsConn → IsSolutionFor 𝒰 Λ v₀ → IsSolutionFor 𝒰 Λ u₀ →
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v₀), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u₀), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
      MeasurableSet[R.S.A.baseEP.bdSigma (wordDeg d w) (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ b (wordDeg d w) (joinSet a a' K K')) ∧
      faceMeasure h 𝒪 Θ hΘ b eN eP w hm (bdPart R 𝒰 Λ b (wordDeg d w) (joinSet a a' K K')) =
        e * ∑ S : Finset (Fin w.length), ∑ M : Weyl.PMatch (I.LP a) (I.LN a') with M.dom.Nonempty ∧ I.joinCls a a' M = b,
          (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (I.faceWeight a a' M : ℝ) *
            (classMeasure h 𝒪 Θ hΘ a (Weyl.restrictWord w S) K * classMeasure h 𝒪 Θ hΘ a' (Weyl.restrictWord w Sᶜ) K')

end Face

end SFT
