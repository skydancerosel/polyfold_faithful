import SFT.MarkedInvariance.UnionGermPoint
import SFT.MarkedInvariance.UnionStatements
import SFT.MarkedInvariance.UnionBranchesNear
import SFT.Lift.AdmissibleExample

/-!
# The oriented branches near a union, for the chosen lists of the ends

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4.

* `Building.IsSplit.ends_add`: the ends of a union are those of its two parts.
* **`UnionCuts.eventually_listBranches`**: at all solutions near a union the weighted oriented branches are the fibre products of those at the parts, with the orientations which belong to the chosen lists of the ends of each class. The sign is `unionListSign`.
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
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **The ends of a union** are those of the second and of the first part. -/
theorem Building.IsSplit.ends_add {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} (ht : α.data.top = 0) {W₁ W₂ : Set α.dom.S} (hW : α.IsSplit ha W₁ W₂) :
    α.cls.1.2.2.1 = (Building.part hW.right).cls.1.2.2.1 + (Building.part hW.left).cls.1.2.2.1 ∧ α.cls.1.2.2.2 = (Building.part hW.right).cls.1.2.2.2 + (Building.part hW.left).cls.1.2.2.2 := by
  have h1 := hW.inv_add ht
  have e1 : (Building.part hW.left).cls.1.2.2.1 + (Building.part hW.right).cls.1.2.2.1 = α.cls.1.2.2.1 := (congrArg (fun i : Invariants H => i.2.1) h1).trans (add_zero _)
  have e2 : (Building.part hW.left).cls.1.2.2.2 + (Building.part hW.right).cls.1.2.2.2 = α.cls.1.2.2.2 := (congrArg (fun i : Invariants H => i.2.2) h1).trans (add_zero _)
  exact ⟨e1.symm.trans (add_comm _ _), e2.symm.trans (add_comm _ _)⟩

/-- The block of the constant spheres has no ends. -/
theorem ends_blockSphereCls : (blockSphereCls (H := H)).1.2.2.1 = 0 ∧ (blockSphereCls (H := H)).1.2.2.2 = 0 := ⟨rfl, rfl⟩

variable {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)}
  {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} {W₁ W₂ : Set α.dom.S}

/-- The orientations at the parts `x₁ ⊔ c`, `x₂ ⊔ c`, `c`. -/
def cutPartOr (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) (hW : α.IsSplit ha W₁ W₂) (m : Fin 3 → ℕ) : Fin 3 → PtOrientation R hn hR
  | 0 => 𝒪.o (Building.part hW.left).cls (m 0)
  | 1 => 𝒪.o (Building.part hW.right).cls (m 1)
  | 2 => 𝒪.o blockSphereCls (m 2)

/-- The parts of the solution set in which the parts of a union lie. -/
def cutPartSets (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (hW : α.IsSplit ha W₁ W₂) (m : Fin 3 → ℕ) : Fin 3 → Set R.S.A.Obj
  | 0 => indexClassPart R 𝒰 (Building.part hW.left).cls (m 0)
  | 1 => indexClassPart R 𝒰 (Building.part hW.right).cls (m 1)
  | 2 => indexClassPart R 𝒰 blockSphereCls (m 2)

variable {hW : α.IsSplit ha W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x)

set_option maxHeartbeats 3200000 in
-- the orientations at four objects
/-- **The weighted oriented branches at all solutions near a union**, for the orientations which belong to the chosen lists of the ends. -/
theorem UnionCuts.eventually_listBranches (h : PerturbationOver R 𝒰 Λ) (hP : UnionPerturbation 𝒰 Λ) (hm : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → γ.IsMarked) (hN : H.IsNondegenerate)
    (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) (hα : IsSolutionFor 𝒰 Λ α) (hok : α.cls.EndsOK 𝔉.orbPar)
    (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) {m : ℕ} {mb : Fin 3 → ℕ} (hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls m) (hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (C.F.xb b) ∈ cutPartSets R 𝒰 hW mb b) :
    ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), IsOneSol R 𝒰 Λ a → ∀ (y : R.S.A.X.PObj.Level 1) (yb : Fin 3 → R.S.A.X.PObj.Level 1) (_ : R.S.A.X.PObj.levelVal 1 y = a) (hy : R.S.A.X.PObj.levelVal 1 y ∈ C.O)
      (hk : ∀ b, C.cut b (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 (yb b)) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hsb : ∀ b, R.S.A.X.PObj.levelVal 1 (yb b) ∈ R.S.A.X.PObj.smoothSet),
      IsUnionBranches (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) (fun b => C.D b hy (hk b)) (𝒪.o α.cls m _ hs) (fun b => cutPartOr 𝒪 hW mb b _ (hsb b)) (unionListSign hN 𝔉.orbPar L (Building.part hW.left).cls (Building.part hW.right).cls α.cls) := by
  obtain ⟨ok₀, ok₁⟩ := hW.endsOK C.top hok
  obtain ⟨e1, e2⟩ := hW.ends_add C.top
  have L0 : L 0 = [] := by
    have h1 := hL 0 fun o ho => by simp at ho
    exact List.map_eq_nil_iff.1 ((Multiset.coe_eq_zero _).1 h1)
  obtain ⟨o, ho, hol⟩ := h.exists_orientation_lists hn hR 𝔉 α.cls m hok.1 hok.2
    (((L (Building.part hW.right).cls.1.2.2.1).map fun g => some g.1) ++ (L (Building.part hW.left).cls.1.2.2.1).map fun g => some g.1) (((L (Building.part hW.right).cls.1.2.2.2).map fun g => some g.1) ++ (L (Building.part hW.left).cls.1.2.2.2).map fun g => some g.1)
  have hol2 : IsListOrientation R hn hR 𝔉 (cutPartSets R 𝒰 hW mb 2) [] [] (cutPartOr 𝒪 hW mb 2) := by
    have key : ∀ (A B : List (OrbitsStar H)) (o : PtOrientation R hn hR), A = [] → B = [] → IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 (blockSphereCls (H := H)) (mb 2)) A B o → IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 (blockSphereCls (H := H)) (mb 2)) [] [] o := by
      rintro _ _ o rfl rfl h
      exact h
    have h2 : (L (blockSphereCls (H := H)).1.2.2.1).map (fun g => (some g.1 : OrbitsStar H)) = [] := by rw [ends_blockSphereCls.1, L0]; rfl
    have h3 : (L (blockSphereCls (H := H)).1.2.2.2).map (fun g => (some g.1 : OrbitsStar H)) = [] := by rw [ends_blockSphereCls.2, L0]; rfl
    exact fun {_ _} => key _ _ _ h2 h3 (fun {_ _} => 𝒪.lists (blockSphereCls (H := H)) (mb 2) (goodEnds_zero _) (goodEnds_zero _))
  have hbr := hP.hasUnionBranches h hn hR hm 𝔉 α ha W₁ W₂ hW hα x hx C _ _ _ _ (hL _ ok₀.1.1).symm (hL _ ok₀.2.1).symm (hL _ ok₁.1.1).symm (hL _ ok₁.2.1).symm (indexClassPart R 𝒰 α.cls m) (cutPartSets R 𝒰 hW mb) (h.isOpen_indexClassPart _) hxi hxb
    (fun y hy => o y hy) (cutPartOr 𝒪 hW mb) hol (𝒪.lists _ _ ok₀.1 ok₀.2) (𝒪.lists _ _ ok₁.1 ok₁.2) hol2 fun b => by
        match b with
        | 0 => exact 𝒪.isOr _ _ ok₀.1 ok₀.2
        | 1 => exact 𝒪.isOr _ _ ok₁.1 ok₁.2
        | 2 => exact 𝒪.isOr _ _ (goodEnds_zero _) (goodEnds_zero _)
  filter_upwards [hbr, (h.isOpen_indexClassPart _).mem_nhds hxi] with a h1 hai hsol y yb hya hy hk hs hsb
  subst hya
  have h2 := h.isUnionBranches_orComp hn hR hai.1 hsol (𝒪.o α.cls m _ hs) ((h1 hsol).2 y yb rfl hy hk hs hsb)
  have h3 : orComp (o _ hs) (𝒪.o α.cls m _ hs) = ClassIntegrals.endSign (vars hN 𝔉.orbPar) (L α.cls.1.2.2.1) (L α.cls.1.2.2.2) *
      ClassIntegrals.endSign (vars hN 𝔉.orbPar) (L (Building.part hW.right).cls.1.2.2.1 ++ L (Building.part hW.left).cls.1.2.2.1) (L (Building.part hW.right).cls.1.2.2.2 ++ L (Building.part hW.left).cls.1.2.2.2) := by
    refine IsListOrientation.orComp_eq hN (a := α.cls) (k := m) ⟨hok.1, hok.2, ?_, ?_⟩ ⟨hok.1, hok.2, (hL _ hok.1.1).symm, (hL _ hok.2.1).symm⟩ ?_ (𝒪.lists α.cls m hok.1 hok.2) hai hs
    · rw [List.map_append, ← Multiset.coe_add, hL _ ok₁.1.1, hL _ ok₀.1.1, e1]
    · rw [List.map_append, ← Multiset.coe_add, hL _ ok₁.2.1, hL _ ok₀.2.1, e2]
    · rw [List.map_append, List.map_append]; exact hol
  have h4 : unionSign 𝔉.orbPar ((L (Building.part hW.right).cls.1.2.2.1).map fun g => some g.1) ((L (Building.part hW.left).cls.1.2.2.2).map fun g => some g.1) * orComp (o _ hs) (𝒪.o α.cls m _ hs) =
      unionListSign hN 𝔉.orbPar L (Building.part hW.left).cls (Building.part hW.right).cls α.cls := by
    rw [h3, unionSign, unionListSign, List.map_map, List.map_map]
    rfl
  exact h4 ▸ h2

end SFT
