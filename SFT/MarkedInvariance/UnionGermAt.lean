import SFT.MarkedInvariance.UnionGermNear
import SFT.MarkedInvariance.UnionGermLists
import SFT.MarkedInvariance.UnionGermTangent

/-!
# The weighted sheets at one solution near a union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.3 and 9.5.

Let `x` lie over a union `x₁ ⊔ x₂ ⊔ c`, and let `y` be a solution near `x` with the parts `y₀`, `y₁`, `y₂`.

* **`UnionCuts.tangentWeight_at`**: the weighted oriented tangent spaces of `Nᵢ × ℝᵏ`, for the sheets `Nᵢ` at `x`, are those of the products of the sheets at the two parts, up to the sign `(-1)^{pk} s s₂`. Here `s` is `unionListSign`, and `s₂` is the sign of the sheet at the constant sphere.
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

variable {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)}
  {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit ha W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x) (K : ∀ b : Fin 3, SphereCoords R 𝒰 Λ e q₁ q₀ (C.F.xb b))

/-- The dimensions at the three parts. -/
def cutDims (p₀ p₁ k : ℕ) : Fin 3 → ℕ
  | 0 => p₀
  | 1 => p₁
  | 2 => k + 0

/-- A local structure of the solutions in the class `a` of dimension `p` near `x₀`. -/
abbrev ClassStructure (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (a : BClass H) (p : ℕ) (x₀ : R.S.A.X.PObj.Level 1) := R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 a (p : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₀)

/-- The structure describes the orientation `𝒪` of the class. -/
abbrev ClassStructure.IsFor {a : BClass H} {p : ℕ} {x₀ : R.S.A.X.PObj.Level 1} (S : ClassStructure R 𝒰 Λ a p x₀) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) : Prop :=
  S.Represents (extT (indexClassPart R 𝒰 a (p : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (𝒪.o a p)))

variable {hN : H.IsNondegenerate} {𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L} {p₀ p₁ m p p' : ℕ}
  {S : ClassStructure R 𝒰 Λ α.cls m x} {V : Set R.S.A.Obj} {hV : IsOpen V} {c : ∀ i, R.S.A.X.PObj.GraphChart m (S.M i ∩ V)} (hc : ∀ i, IsSheetMap (c i) (C.F' K) (C.T' K))
  {S₁ : ClassStructure R 𝒰 Λ (Building.part hW.right).cls p₁ (C.F.xb 1)} {V₁ : Set R.S.A.Obj} {hV₁ : IsOpen V₁} {c₁ : ∀ i, R.S.A.X.PObj.GraphChart p₁ (S₁.M i ∩ V₁)} (hc₁ : ∀ i, IsSheetMap (c₁ i) (K 1).F (K 1).T)
  {S₀ : ClassStructure R 𝒰 Λ (Building.part hW.left).cls p₀ (C.F.xb 0)} {V₀ : Set R.S.A.Obj} {hV₀ : IsOpen V₀} {c₀ : ∀ i, R.S.A.X.PObj.GraphChart p₀ (S₀.M i ∩ V₀)} (hc₀ : ∀ i, IsSheetMap (c₀ i) (K 0).F (K 0).T)
  {S₂ : ClassStructure R 𝒰 Λ (blockSphereCls (H := H)) (k + 0) (C.F.xb 2)} {V₂ : Set R.S.A.Obj} {c₂ : ∀ i, R.S.A.X.PObj.GraphChart (k + 0) (S₂.M i ∩ V₂)}

set_option maxHeartbeats 6400000 in
-- the statement has the sheets at four objects
/-- **The weighted oriented tangent spaces at one solution `y` near a union.** -/
theorem UnionCuts.tangentWeight_at (h : PerturbationOver R 𝒰 Λ) (hV₂ : IsOpen V₂) (hc₂ : ∀ i, IsSheetMap (c₂ i) (K 2).F (K 2).T) (hS : S.IsFor 𝒪) (hS₁ : S₁.IsFor 𝒪) (hS₀ : S₀.IsFor 𝒪) (hS₂ : S₂.IsFor 𝒪) (hm : m = k + p' + p) (hp₁ : p₁ = k + p') (hp₀ : p₀ = k + p) (hd : m + k = p₁ + p₀)
    {y : R.S.A.X.PObj.Level 1} {yb : Fin 3 → R.S.A.X.PObj.Level 1} (hk : ∀ b, C.cut b (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 (yb b)) (hy : R.S.A.X.PObj.levelVal 1 y ∈ C.O) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet)
    (hsb : ∀ b, R.S.A.X.PObj.levelVal 1 (yb b) ∈ R.S.A.X.PObj.smoothSet) (sol : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y)) (solb : ∀ b, IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 (yb b)))
    (hB : IsUnionBranches (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) (fun b => C.D b hy (hk b)) (𝒪.o α.cls m _ hs) (fun b => cutPartOr 𝒪 hW (cutDims p₀ p₁ k) b _ (hsb b)) (unionListSign hN 𝔉.orbPar L (Building.part hW.left).cls (Building.part hW.right).cls α.cls))
    (aV : R.S.A.X.PObj.levelVal 1 y ∈ S.U ∩ V) (ai : R.S.A.X.PObj.levelVal 1 y ∈ indexClassPart R 𝒰 α.cls m) (a1 : R.S.A.X.PObj.levelVal 1 (yb 1) ∈ S₁.U ∩ V₁) (i1 : R.S.A.X.PObj.levelVal 1 (yb 1) ∈ indexClassPart R 𝒰 (Building.part hW.right).cls p₁)
    (a0 : R.S.A.X.PObj.levelVal 1 (yb 0) ∈ S₀.U ∩ V₀) (i0 : R.S.A.X.PObj.levelVal 1 (yb 0) ∈ indexClassPart R 𝒰 (Building.part hW.left).cls p₀) (a2 : R.S.A.X.PObj.levelVal 1 (yb 2) ∈ S₂.U ∩ V₂) (i2 : R.S.A.X.PObj.levelVal 1 (yb 2) ∈ indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + 0 : ℕ))
    (hder : ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support, ∀ v : R.S.A.X.PObj.tangentFiber y, L v = 0 → ∀ b, ((K b).T (tangentMapOn (C.smooth_cut b) v.1)).1 = ((K 1).T (tangentMapOn (C.smooth_cut 1) v.1)).1)
    (hinj : ∀ a' ∈ V, IsOneSol R 𝒰 Λ a' → C.F' K a' = C.F' K (R.S.A.X.PObj.levelVal 1 y) → a' = R.S.A.X.PObj.levelVal 1 y) (sV : ∀ i, ∀ a ∈ S.M i ∩ V, IsOneSol R 𝒰 Λ a) (kb : ∀ b, R.S.A.X.PObj.levelVal 1 (yb b) ∈ (K b).V)
    (sV₁ : ∀ i, ∀ a ∈ S₁.M i ∩ V₁, IsOneSol R 𝒰 Λ a) (sV₀ : ∀ i, ∀ a ∈ S₀.M i ∩ V₀, IsOneSol R 𝒰 Λ a) (kV₁ : V₁ ⊆ (K 1).V) (kV₀ : V₀ ⊆ (K 0).V)
    (r₁ : ∀ i, ∀ a ∈ S₁.M i ∩ V₁, ((hc₁ i).imageSheet ((S₁.orient i).restrict hV₁).tangent).RegularAt ((K 1).F a)) (r₀ : ∀ i, ∀ a ∈ S₀.M i ∩ V₀, ((hc₀ i).imageSheet ((S₀.orient i).restrict hV₀).tangent).RegularAt ((K 0).F a))
    {A₁ : Set (Par k)} {B₁ : Set (K 1).G} (oA₁ : IsOpen A₁) (oB₁ : IsOpen B₁) (hsh₁ : ∀ i, ∀ t ∈ A₁, ∀ t' ∈ A₁, ∀ v ∈ B₁, (t, v) ∈ ((hc₁ i).imageSheet ((S₁.orient i).restrict hV₁).tangent).carrier → (t', v) ∈ ((hc₁ i).imageSheet ((S₁.orient i).restrict hV₁).tangent).carrier)
    (w₁ : (K 1).F (R.S.A.X.PObj.levelVal 1 (yb 1)) ∈ A₁ ×ˢ B₁) {A₀ : Set (Par k)} {B₀ : Set (K 0).G} (oA₀ : IsOpen A₀) (oB₀ : IsOpen B₀)
    (hsh₀ : ∀ i, ∀ t ∈ A₀, ∀ t' ∈ A₀, ∀ v ∈ B₀, ((t, v) ∈ ((hc₀ i).imageSheet ((S₀.orient i).restrict hV₀).tangent).carrier ↔ (t', v) ∈ ((hc₀ i).imageSheet ((S₀.orient i).restrict hV₀).tangent).carrier) ∧ ((hc₀ i).imageSheet ((S₀.orient i).restrict hV₀).tangent).posFrames (t, v) = ((hc₀ i).imageSheet ((S₀.orient i).restrict hV₀).tangent).posFrames (t', v))
    (w₀ : (K 0).F (R.S.A.X.PObj.levelVal 1 (yb 0)) ∈ A₀ ×ˢ B₀) {s₂ : ℚ} {L₂ : R.S.A.X.PObj.tangentFiber (yb 2) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (yb 2)}} (l₂ : (linearization R.F (pullΛ R Λ) (yb 2)).support = {L₂}) (l₂' : linearization R.F (pullΛ R Λ) (yb 2) L₂ = 1)
    (t₂ : ∀ t : Par k, ∃ v : R.S.A.X.PObj.tangentFiber (yb 2), L₂ v = 0 ∧ (K 2).T v.1 = (t, 0)) (f₂ : ∀ v : Fin k → R.S.A.X.PObj.tangentFiber (yb 2), (∀ i, L₂ (v i) = 0) → (∀ i, (K 2).T (v i).1 = (parBasis k i, 0)) → frameSign (linOr (isTameFredholm_rep hn hR).1.2 (hsb 2) (𝒪.o (blockSphereCls (H := H)) (k + 0) _ (hsb 2)) L₂) (fun i => (v i).1) = s₂)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hεs : ε = (-1 : ℝ) ^ (p * k) * (unionListSign hN 𝔉.orbPar L (Building.part hW.left).cls (Building.part hW.right).cls α.cls * s₂ : ℚ)) {t' : Par k} (ht' : t' ∈ A₀) :
    Sheet.tangentWeight (fun i => ((((hc i).imageSheet ((S.orient i).restrict hV).tangent).prod (Sheet.full k)).map (swapE k (K 1).G (K 0).G)).cast hd) (fun i => (S.σ i : ℝ)) ((K 1).F (R.S.A.X.PObj.levelVal 1 (yb 1)), (t', ((K 0).F (R.S.A.X.PObj.levelVal 1 (yb 0))).2)) =
      Sheet.tangentWeight (fun z : S₁.ι × S₀.ι => (((hc₁ z.1).imageSheet ((S₁.orient z.1).restrict hV₁).tangent).prod ((hc₀ z.2).imageSheet ((S₀.orient z.2).restrict hV₀).tangent)).signed hε) (fun z => (S₁.σ z.1 : ℝ) * (S₀.σ z.2 : ℝ)) ((K 1).F (R.S.A.X.PObj.levelVal 1 (yb 1)), (t', ((K 0).F (R.S.A.X.PObj.levelVal 1 (yb 0))).2)) := by
  obtain ⟨i₂, hi₂⟩ := h.exists_sheet_mem hn hR S₂ a2.1 i2 (solb 2)
  obtain ⟨L', hL', e₂, k₂⟩ := h.exists_branch_sheet (hF := (isTameFredholm_rep hn hR).1) (isTameFredholm_rep hn hR).2 (indexClassPart_subset _) (hsb 2) S₂ hS₂ hi₂
  obtain rfl : L' = L₂ := by rw [l₂] at hL'; exact Finset.mem_singleton.1 hL'
  have hFy : C.F' K (R.S.A.X.PObj.levelVal 1 y) = ((K 1).F (R.S.A.X.PObj.levelVal 1 (yb 1)), ((K 0).F (R.S.A.X.PObj.levelVal 1 (yb 0))).2) := by rw [← hk 1, ← hk 0]; rfl
  have hD : ∀ b (v : R.S.A.X.PObj.tangentFiber y), (C.D b hy (hk b) v).1 = tangentMapOn (C.smooth_cut b) v.1 := fun b v => tangentMapOnCLM_apply (C.smooth_cut b) hy (hk b) v
  refine tangentWeight_union hB hc (fun i => (S.orient i).restrict hV) hc₁ (fun i => (S₁.orient i).restrict hV₁) hc₀ (fun i => (S₀.orient i).restrict hV₀) (hc₂ i₂) ((S₂.orient i₂).restrict hV₂)
    (h.sum_sheets hn hR S hS hs aV.1 ai sol hV aV.2) (h.sum_sheets hn hR S₁ hS₁ (hsb 1) a1.1 i1 (solb 1) hV₁ a1.2) (h.sum_sheets hn hR S₀ hS₀ (hsb 0) a0.1 i0 (solb 0) hV₀ a0.2) l₂' (fun L hL => by rw [l₂] at hL; exact Finset.mem_singleton.1 hL) ⟨hi₂, a2.2⟩
    ((SubmanifoldOrientation.restrict_tangent _ hV₂ a2.2).trans e₂.symm) hFy (fun v => ?_) (fun L hL v hv => ?_) (fun i hi t => ?_) (fun i hi t => ?_) (fun t => ?_) hm hp₁ hp₀ f₂ hε hεs hd (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) fun i => hsh₀ i _ ht' _ w₀.1 _ w₀.2
  · change ((K 1).T (tangentMapOn (C.smooth_cut 1) v.1), ((K 0).T (tangentMapOn (C.smooth_cut 0) v.1)).2) = _
    rw [← hD 1 v, ← hD 0 v]
  · have h1 := hder L hL v hv
    refine ⟨?_, ?_⟩
    · change ((K 0).T (C.D 0 hy (hk 0) v).1).1 = ((K 1).T (C.D 1 hy (hk 1) v).1).1
      rw [hD, hD]; exact h1 0
    · change ((K 2).T (C.D 2 hy (hk 2) v).1).1 = ((K 1).T (C.D 1 hy (hk 1) v).1).1
      rw [hD, hD]; exact h1 2
  · exact (K 1).exists_tangent_shift (hc₁ i) _ oA₁ oB₁ (hsh₁ i) hi w₁ (r₁ i _ hi) t
  · exact (K 0).exists_tangent_shift (hc₀ i) _ oA₀ oB₀ (fun t ht t' ht' v hv => (hsh₀ i t ht t' ht' v hv).1.1) hi w₀ (r₀ i _ hi) t
  · obtain ⟨v, hv, h1⟩ := t₂ t
    refine ⟨v.1, ?_, h1⟩
    have h2 : R.S.A.X.PObj.submanifoldTangent (S₂.M i₂ ∩ V₂) (R.S.A.X.PObj.levelVal 1 (yb 2)) = R.S.A.X.PObj.submanifoldTangent (S₂.M i₂) (R.S.A.X.PObj.levelVal 1 (yb 2)) := submanifoldTangent_inter_isOpen hV₂ a2.2
    rw [h2, k₂]
    exact ⟨v, hv, rfl⟩
  · obtain ⟨a', ha', h1⟩ := ((hc i).carrier_imageSheet _).subset hi
    exact hinj a' ha'.2 (sV i a' ha') h1 ▸ ha'
  · obtain ⟨a', ha', h1⟩ := ((hc₁ i).carrier_imageSheet _).subset hi
    exact (K 1).inj a' (kV₁ ha'.2).1 (kV₁ ha'.2).2 _ (kb 1).1 (kb 1).2 (sV₁ i a' ha') (solb 1) h1 ▸ ha'
  · obtain ⟨a', ha', h1⟩ := ((hc₀ i).carrier_imageSheet _).subset hi
    exact (K 0).inj a' (kV₀ ha'.2).1 (kV₀ ha'.2).2 _ (kb 0).1 (kb 0).2 (sV₀ i a' ha') (solb 0) h1 ▸ ha'

end SFT
