import SFT.MarkedInvariance.UnionGermValues
import SFT.MarkedInvariance.SphereSheets
import SFT.Orbit.Submersion

/-!
# The sheets near a union in the coordinates of its two parts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.3 and 9.5.

Let `x` lie over a union `x₁ ⊔ x₂ ⊔ c`, and let coordinates (value of the sphere, rest) be given at the objects over `x₁ ⊔ c`, `x₂ ⊔ c`.

* `UnionCuts.F'`, `UnionCuts.T'`: the coordinates (value, rest of `x₂`; rest of `x₁`) near `x`, and their derivative.
* **`PerturbationOver.exists_union_sheets`**: the sheets of a local structure at `x` are mapped by these coordinates to sheets, and the integrals of the forms are integrals over them.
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

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}

variable {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit ha W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x)
  {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} (K : ∀ b : Fin 3, SphereCoords R 𝒰 Λ e q₁ q₀ (C.F.xb b))

/-- **The coordinates near a union**: those of the second part, and the rest of the first part. -/
def UnionCuts.F' (a : R.S.A.Obj) : (Par k × (K 1).G) × (K 0).G := ((K 1).F (C.cut 1 a), ((K 0).F (C.cut 0 a)).2)

/-- The derivative of the coordinates near a union, on tangent vectors. -/
def UnionCuts.T' (v : R.S.A.X.PObj.TangentSpace) : (Par k × (K 1).G) × (K 0).G := ((K 1).T (tangentMapOn (C.smooth_cut 1) v), ((K 0).T (tangentMapOn (C.smooth_cut 0) v)).2)

variable (h : PerturbationOver R 𝒰 Λ) (hP : UnionPerturbation 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hm : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → γ.IsMarked)
  (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr)
include h hP hn hR hm hz

/-- **The derivative of the coordinates near a union is injective on the kernels** at `x`. -/
theorem UnionCuts.eq_zero_of_T' (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hx : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x)) {L : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization R.F (pullΛ R Λ) x).support)
    {v : R.S.A.X.PObj.tangentFiber x} (hv : L v = 0) (h0 : C.T' K v.1 = 0) : v = 0 := by
  obtain ⟨k1, k2⟩ := (C.eventually_kernels h hP hR hn hm).self_of_nhds hx
  obtain ⟨-, -, hV, -⟩ := (C.eventually_values h hP hn hR hm K).self_of_nhds hx
  have hd := (C.eventually_derivs h hP hn hR hm K hz).self_of_nhds hx x rfl L hL v hv 0
  have h1 : (K 1).T (tangentMapOn (C.smooth_cut 1) v.1) = 0 := congrArg Prod.fst h0
  have h2 : (K 0).T (tangentMapOn (C.smooth_cut 0) v.1) = 0 := Prod.ext (hd.trans (congrArg Prod.fst h1)) (congrArg (fun z : (Par k × (K 1).G) × (K 0).G => z.2) h0)
  have key : ∀ b, (K b).T (tangentMapOn (C.smooth_cut b) v.1) = 0 → C.D b C.mem (C.cut_x b) v = 0 := fun b hb => by
    have e1 : (C.D b C.mem (C.cut_x b) v).1 = tangentMapOn (C.smooth_cut b) v.1 := tangentMapOnCLM_apply (C.smooth_cut b) C.mem (C.cut_x b) v
    obtain ⟨L', hL', h3⟩ := k2 x rfl L hL b (C.F.xb b) (C.cut_x b).symm
    have h4 := h3 v hv _ e1
    have hV' := (C.cut_x b) ▸ hV b
    refine (K b).ker _ hV'.1 hV'.2 ((C.cut_x b) ▸ k1 b) L' hL' _ h4 ?_
    rw [← (K b).T_eq (congrArg (R.S.A.X.PObj.levelVal 1) (tangentProj_eq_of_mem_fiber (C.D b C.mem (C.cut_x b) v).2)), e1]
    exact hb
  obtain ⟨hF, -⟩ := isTameFredholm_rep hn hR
  have hsb : ∀ b, R.S.A.X.PObj.levelVal 1 (C.F.xb b) ∈ R.S.A.X.PObj.smoothSet := fun b => by
    rw [← C.cut_x b]
    exact mem_smoothSet_of_isScSmoothOn (C.smooth_cut b) C.mem hs
  exact C.eq_zero_of_cut hR hF.1.1.1 hs hsb C.nonempty_inter (key 0 h2) (key 1 h1)

set_option maxHeartbeats 1600000 in
/-- **The sheets near a union**, in the coordinates of the two parts. -/
theorem PerturbationOver.exists_union_sheets (hx : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x)) {a : BClass H} {p : ℕ} (hp : 0 < p) (S : R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 a p).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x))
    {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy} (hS : S.Represents (extT (indexClassPart R 𝒰 a p) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o)))
    (hSm : ∀ i, S.M i ∈ (R.S.A.baseEP.epFormsInftyEval p).msheets) {U : Set R.S.A.Obj} (hU : U ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x)) :
    ∃ (V : Set R.S.A.Obj) (hV : IsOpen V) (c : ∀ i, R.S.A.X.PObj.GraphChart p (S.M i ∩ V)) (hc : ∀ i, IsSheetMap (c i) (C.F' K) (C.T' K)), R.S.A.X.PObj.levelVal 1 x ∈ V ∧ V ⊆ U ∧ V ⊆ S.U ∩ C.O ∧ (∀ i, ∀ y ∈ S.M i ∩ V, IsOneSol R 𝒰 Λ y) ∧
      (∀ i, ∀ y ∈ S.M i ∩ V, ((hc i).imageSheet ((S.orient i).restrict hV).tangent).RegularAt (C.F' K y)) ∧ ∀ (ζ : R.S.A.baseEP.X.epForms p) (η : (Par k × (K 1).G) × (K 0).G → ((Par k × (K 1).G) × (K 0).G) [⋀^Fin p]→ₗ[ℝ] ℝ),
        (∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y ∈ V → IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y) → ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support, ∀ v : Fin p → R.S.A.X.PObj.tangentFiber y, (∀ l, L (v l) = 0) → ζ.1 y v = η (C.F' K (R.S.A.X.PObj.levelVal 1 y)) fun l => C.T' K (v l).1) →
          (∀ i (B : Set ((Par k × (K 1).G) × (K 0).G)), IntegrableOn (((hc i).imageSheet ((S.orient i).restrict hV).tangent).dens η) (((hc i).imageSheet ((S.orient i).restrict hV).tangent).par B)) ∧
            ∀ i (D : Set R.S.A.Obj) (B : Set ((Par k × (K 1).G) × (K 0).G)), MeasurableSet[borel R.S.A.Obj] D → D ⊆ V → (∀ b ∈ S.M i ∩ V, b ∈ D ↔ C.F' K b ∈ B) → ∀ y₀, partInteg (A := R.S.A.baseEP) (S.M i) (S.orient i) ζ y₀ D = ((hc i).imageSheet ((S.orient i).restrict hV).tangent).integ η B := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  let P := R.S.A.X.PObj
  have hker : ∀ i, ∀ y : P.Level 1, P.levelVal 1 y ∈ S.M i → ∃ L ∈ (linearization R.F (pullΛ R Λ) y).support, P.submanifoldTangent (S.M i) (P.levelVal 1 y) = Subtype.val '' (LinearMap.ker L : Set (P.tangentFiber y)) := fun i y hy => by
    obtain ⟨L, h1, -, h2⟩ := h.exists_branch_sheet (hF := (isTameFredholm_rep hn hR).1) (isTameFredholm_rep hn hR).2 (fun z hz => hz.1) ((S.isSmoothSubmanifold i).subset_smoothSet hy) S hS hy
    exact ⟨L, h1, h2⟩
  have hd0 : P.degIndex (P.levelVal 1 x) = 0 := by
    obtain ⟨γ, h1, h2, -⟩ := hx
    exact (degIndex_eq_top h1).trans h2
  have hnear : ∀ᶠ y in 𝓝 (P.levelVal 1 x), (y ∈ U ∧ y ∈ S.U) ∧ ((∃ i, y ∈ S.M i) → IsOneSol R 𝒰 Λ y ∧ ∀ b, C.cut b y ∈ (K b).V) ∧ P.degIndex y = 0 ∧ y ∈ C.O := by
    filter_upwards [hU, S.isOpen_U.mem_nhds S.mem_U, C.eventually_values h hP hn hR hm K, h.eventually_isOneSol hR hx S, lemma_2_4_3 P (P.levelVal 1 x), C.isOpen_O.mem_nhds C.mem] with y h1 h2 h3 h4 h5 h6
    exact ⟨⟨h1, h2⟩, fun hi => ⟨h4 hi, (h3 (h4 hi)).2.2.1⟩, Nat.le_zero.1 (h5.trans_eq hd0), h6⟩
  obtain ⟨U', hUs, hU', hxU'⟩ := _root_.mem_nhds_iff.1 hnear
  have hinj : ∀ i, InjOn (C.T' K) (P.submanifoldTangent (S.M i) (P.levelVal 1 x)) := fun i β hβ β' hβ' hββ' => by
    obtain ⟨L, hL, h2⟩ := hker i x (S.mem_M i)
    obtain ⟨v, hv, rfl⟩ := h2.subset hβ
    obtain ⟨w, hw, rfl⟩ := h2.subset hβ'
    have hx' := (C.eventually_values h hP hn hR hm K).self_of_nhds hx
    have hl : C.T' K (v - w).1 = 0 := by
      have e1 : ∀ b (u : P.tangentFiber x), (K b).T (tangentMapOn (C.smooth_cut b) u.1) = (K b).TL ((C.cut_x b) ▸ hx'.2.2.1 b) (C.D b C.mem (C.cut_x b) u) := fun b u => by
        rw [(K b).TL_apply]
        exact congrArg (K b).T (tangentMapOnCLM_apply (C.smooth_cut b) C.mem (C.cut_x b) u).symm
      unfold UnionCuts.T' at hββ' ⊢
      simp only [e1, map_sub] at hββ' ⊢
      exact Prod.ext (sub_eq_zero.2 (congrArg Prod.fst hββ')) ((Prod.snd_sub _ _).trans (sub_eq_zero.2 (congrArg (fun z : (Par k × (K 1).G) × (K 0).G => z.2) hββ')))
    exact congrArg Subtype.val (sub_eq_zero.1 (C.eq_zero_of_T' K h hP hn hR hm hz ((S.isSmoothSubmanifold i).subset_smoothSet (S.mem_M i)) hx hL (by rw [map_sub, LinearMap.mem_ker.1 hv, LinearMap.mem_ker.1 hw, sub_self]) hl))
  have hstr : ∀ i, ∀ y ∈ S.M i ∩ U', StrictAlong P (S.M i) (C.F' K) (C.T' K) y := fun i y hy => by
    have h1 := hUs hy.2
    have h2 := fun b => (K b).strictAlong_map (S.isSmoothSubmanifold i) (C.smooth_cut b) hy.1 h1.2.2.2 ((h1.2.1 ⟨i, hy.1⟩).2 b)
    exact (h2 1).prodMk ((h2 0).comp hy.1 (g := (Prod.snd : Par k × (K 0).G → (K 0).G)) (g' := ContinuousLinearMap.snd ℝ _ _) hasStrictFDerivAt_snd)
  have hcon : ∀ i, ∀ y ∈ S.M i, y ∈ U' → ∀ V : Set R.S.A.Obj, IsOpen V → y ∈ V → ContAlong P (S.M i ∩ V) (C.T' K) y := fun i y hy hyU V hV hyV => by
    have h1 := hUs hyU
    have h2 := fun b => (K b).contAlong_map (S.isSmoothSubmanifold i) (C.smooth_cut b) hy h1.2.2.2 ((h1.2.1 ⟨i, hy⟩).2 b)
    exact ContAlong.inter_isOpen ((h2 1).prodMk fun φ hφ hyφ e' he hc => continuous_snd.continuousAt.comp_continuousWithinAt (h2 0 φ hφ hyφ e' he hc)) hV hyV
  obtain ⟨V, hV, c, hc, hxV, hVU, main⟩ := exists_germ_charts (A := R.S.A.baseEP) S.isSubmanifoldOfDim hSm S.orient hp S.mem_M hU' hxU' hstr (fun i => by simpa only [inter_univ] using hcon i _ (S.mem_M i) hxU' univ isOpen_univ (mem_univ _)) hinj
  have hVs := fun y (hy : y ∈ V) => hUs (hVU hy)
  refine ⟨V, hV, c, hc, hxV, fun y hy => (hVs y hy).1.1, fun y hy => ⟨(hVs y hy).1.2, (hVs y hy).2.2.2⟩, fun i y hy => ((hVs y hy.2).2.1 ⟨i, hy.1⟩).1, fun i y hy => ?_, fun ζ η hη => ?_⟩
  · refine (hc i).regularAt_imageSheet _ hy (fun β hβ => ?_) (hcon i y hy.1 (hVU hy.2) V hV hy.2)
    have h2 : P.levelVal 1 (P.tangentProj β) = y := levelVal_tangentProj_of_mem hβ
    have h3 := MPolyfold.isReducedVec_of_degIndex_eq_zero (isTame_rep R) (x := P.tangentProj β) (h2.symm ▸ (S.isSmoothSubmanifold i).subset_smoothSet hy.1) (h2.symm ▸ (hVs y hy.2).2.2.1) (α := β) rfl
    rwa [h2] at h3
  · refine main ζ η fun i y hy v hv => ?_
    obtain ⟨L, hL, h2⟩ := hker i y hy.1
    refine hη y hy.2 ((hVs _ hy.2).2.1 ⟨i, hy.1⟩).1 L hL v fun l => ?_
    obtain ⟨w, hw, h3⟩ := h2.subset (hv l)
    rw [← Subtype.ext h3]
    exact hw

end SFT
