import GWMemoir.General.BubbleTreeState
import GWMemoir.General.BubbleTreeSphereGluing
import GWMemoir.General.DeformationGood
import GWMemoir.General.DomainFamilyFixedType
import GWMemoir.General.IndexVectorFields
import GWMemoir.General.ArithmeticGenus

/-!
# An effective family which is constant on an attached sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Propositions 2.5, 2.7 and 2.8.  Let the sphere
`S²` be attached to the noded surface `X` at a point `x`.  As `H¹(S², j, Z) = 0` for three points `Z`, an effective family of
structures on `X`, continued by the constant structure on `S²`, is an effective family on the surface with the sphere.

## Main results

* `smoothField_sum`, `smoothVectorField_sum`, `smoothFamilyAt_sum`, `isDbar_attach`: fields on a disjoint union.
* **`mem_imDbar_sphere`**: `Ω^{0,1}(S²) = ∂̄ Γ₀(Z)` for three points `Z`.
* `represents_attach`: the condition of effectivity on the surface with the sphere.
* **`exists_family_attach`**: the family, together with small discs on which it is constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. Fields on a disjoint union -/

section Sum

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M']

lemma inTC_inl (A : M ⊕ M' → E2 →L[ℝ] E2) (x₀ : M) :
    ∀ᶠ x in 𝓝 x₀, inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id A (Sum.inl x₀) (Sum.inl x) =
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (fun q => A (Sum.inl q)) x₀ x := by
  filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with x hx
  have hx' := mem_chart_source_inl (M' := M') hx
  rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx' hx',
    inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx hx]
  simp only [id, coordChange_inl]

lemma inTC_inr (A : M ⊕ M' → E2 →L[ℝ] E2) (x₀ : M') :
    ∀ᶠ x in 𝓝 x₀, inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id A (Sum.inr x₀) (Sum.inr x) =
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (fun q => A (Sum.inr q)) x₀ x := by
  filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with x hx
  have hx' := mem_chart_source_inr (M := M) hx
  rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx' hx',
    inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx hx]
  simp only [id, coordChange_inr]

lemma smoothField_sum {A : M ⊕ M' → E2 →L[ℝ] E2} : SmoothField A ↔
    SmoothField (fun q => A (Sum.inl q)) ∧ SmoothField (fun q => A (Sum.inr q)) := by
  constructor
  · intro h
    refine ⟨fun x₀ => ?_, fun x₀ => ?_⟩
    · exact (contMDiffAt_inl_iff.1 (h (Sum.inl x₀))).congr_of_eventuallyEq ((inTC_inl A x₀).mono fun x hx => hx.symm)
    · exact (contMDiffAt_inr_iff.1 (h (Sum.inr x₀))).congr_of_eventuallyEq ((inTC_inr A x₀).mono fun x hx => hx.symm)
  · rintro ⟨h1, h2⟩ (x₀ | x₀)
    · rw [contMDiffAt_inl_iff]
      exact (h1 x₀).congr_of_eventuallyEq (inTC_inl A x₀)
    · rw [contMDiffAt_inr_iff]
      exact (h2 x₀).congr_of_eventuallyEq (inTC_inr A x₀)

lemma smoothVectorField_sum {ξ : M ⊕ M' → E2} : SmoothVectorField ξ ↔
    SmoothVectorField (fun q => ξ (Sum.inl q)) ∧ SmoothVectorField (fun q => ξ (Sum.inr q)) := by
  have e1 : ∀ x₀ : M, (fun x => tangentCoordChange 𝓘(ℝ, E2) x (Sum.inl x₀) x (ξ x)) ∘ Sum.inl =
      fun x => tangentCoordChange 𝓘(ℝ, E2) x x₀ x (ξ (Sum.inl x)) := fun x₀ => funext fun x => by
    simp only [comp_apply, tangentCoordChange_inl]
  have e2 : ∀ x₀ : M', (fun x => tangentCoordChange 𝓘(ℝ, E2) x (Sum.inr x₀) x (ξ x)) ∘ Sum.inr =
      fun x => tangentCoordChange 𝓘(ℝ, E2) x x₀ x (ξ (Sum.inr x)) := fun x₀ => funext fun x => by
    simp only [comp_apply, tangentCoordChange_inr]
  constructor
  · intro h
    refine ⟨fun x₀ => ?_, fun x₀ => ?_⟩
    · have := contMDiffAt_inl_iff.1 (h (Sum.inl x₀)); rwa [e1] at this
    · have := contMDiffAt_inr_iff.1 (h (Sum.inr x₀)); rwa [e2] at this
  · rintro ⟨h1, h2⟩ (x₀ | x₀)
    · rw [contMDiffAt_inl_iff, e1]; exact h1 x₀
    · rw [contMDiffAt_inr_iff, e2]; exact h2 x₀

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Smooth families on the two summands give a smooth family on the disjoint union. -/
lemma smoothFamilyAt_sum {A : W → M → E2 →L[ℝ] E2} {B : W → M' → E2 →L[ℝ] E2} {v₀ : W} (hA : SmoothFamilyAt A v₀)
    (hB : SmoothFamilyAt B v₀) : SmoothFamilyAt (fun v => (Sum.elim (A v) (B v) : M ⊕ M' → E2 →L[ℝ] E2)) v₀ := by
  rintro (x₀ | x₀)
  · have hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (Sum.elim id fun _ => x₀ : M ⊕ M' → M) :=
      ContMDiff.sumElim contMDiff_id contMDiff_const
    have h1 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞
        (fun z : W × (M ⊕ M') => (z.1, (Sum.elim id fun _ => x₀ : M ⊕ M' → M) z.2)) (v₀, Sum.inl x₀) :=
      contMDiffAt_fst.prodMk (hg.contMDiffAt.comp _ contMDiffAt_snd)
    have h2 := ContMDiffAt.comp (v₀, (Sum.inl x₀ : M ⊕ M')) (hA x₀) h1
    refine h2.congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ q in 𝓝 (Sum.inl x₀ : M ⊕ M'), ∃ y, q = Sum.inl y ∧ y ∈ (chartAt E2 x₀).source := by
      rw [← Topology.IsOpenEmbedding.inl.map_nhds_eq x₀, eventually_map]
      filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with y hy using ⟨y, rfl, hy⟩
    filter_upwards [(continuousAt_snd (p := (v₀, (Sum.inl x₀ : M ⊕ M')))).eventually h3] with ⟨v, q⟩ hq
    obtain ⟨y, hy, hys⟩ := hq
    dsimp only at hy
    subst hy
    have hx' := mem_chart_source_inl (M' := M') hys
    change inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (Sum.elim (A v) (B v)) (Sum.inl x₀) (Sum.inl y) =
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A v) x₀ y
    rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx' hx',
      inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hys hys]
    simp only [id, coordChange_inl, Sum.elim_inl]
  · have hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (Sum.elim (fun _ => x₀) id : M ⊕ M' → M') :=
      ContMDiff.sumElim contMDiff_const contMDiff_id
    have h1 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞
        (fun z : W × (M ⊕ M') => (z.1, (Sum.elim (fun _ => x₀) id : M ⊕ M' → M') z.2)) (v₀, Sum.inr x₀) :=
      contMDiffAt_fst.prodMk (hg.contMDiffAt.comp _ contMDiffAt_snd)
    have h2 := ContMDiffAt.comp (v₀, (Sum.inr x₀ : M ⊕ M')) (hB x₀) h1
    refine h2.congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ q in 𝓝 (Sum.inr x₀ : M ⊕ M'), ∃ y, q = Sum.inr y ∧ y ∈ (chartAt E2 x₀).source := by
      rw [← Topology.IsOpenEmbedding.inr.map_nhds_eq x₀, eventually_map]
      filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with y hy using ⟨y, rfl, hy⟩
    filter_upwards [(continuousAt_snd (p := (v₀, (Sum.inr x₀ : M ⊕ M')))).eventually h3] with ⟨v, q⟩ hq
    obtain ⟨y, hy, hys⟩ := hq
    dsimp only at hy
    subst hy
    have hx' := mem_chart_source_inr (M := M) hys
    change inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (Sum.elim (A v) (B v)) (Sum.inr x₀) (Sum.inr y) =
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (B v) x₀ y
    rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx' hx',
      inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hys hys]
    simp only [id, coordChange_inr, Sum.elim_inr]

variable {k : AlmostComplexStructure E2 M} {k' : AlmostComplexStructure E2 M'}

lemma dC_inl (f : M ⊕ M' → ℂ) (q : M) : dC f (Sum.inl q) = dC (fun p => f (Sum.inl p)) q :=
  mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ)) f q

lemma dC_inr (f : M ⊕ M' → ℂ) (q : M') : dC f (Sum.inr q) = dC (fun p => f (Sum.inr p)) q :=
  mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ)) f q

lemma IsDbar.inl {ξ : M ⊕ M' → E2} {A : M ⊕ M' → E2 →L[ℝ] E2} (h : IsDbar (k.sum k') ξ A) :
    IsDbar k (fun q => ξ (Sum.inl q)) (fun q => A (Sum.inl q)) := fun φ hφ q hq v => by
  have h1 := h _ (holChart_chartInl (k' := k') hφ) (Sum.inl q) ⟨q, hq, rfl⟩ v
  have e1 : ∀ p : M, dC (chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ) (Sum.inl p) = dC φ p := fun p => by
    rw [dC_inl]; congr 1; exact funext fun q => chartInl_apply q
  have e2 : (fun p : M => readVF (chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ) ξ (Sum.inl p)) =
      readVF φ fun q => ξ (Sum.inl q) := funext fun p => by rw [readVF, e1]; rfl
  rw [e1, dC_inl, e2] at h1
  exact h1

lemma IsDbar.inr {ξ : M ⊕ M' → E2} {A : M ⊕ M' → E2 →L[ℝ] E2} (h : IsDbar (k.sum k') ξ A) :
    IsDbar k' (fun q => ξ (Sum.inr q)) (fun q => A (Sum.inr q)) := fun φ hφ q hq v => by
  have h1 := h _ (holChart_chartInr (k := k) hφ) (Sum.inr q) ⟨q, hq, rfl⟩ v
  have e1 : ∀ p : M', dC (chartInr φ : OpenPartialHomeomorph (M ⊕ M') ℂ) (Sum.inr p) = dC φ p := fun p => by
    rw [dC_inr]; congr 1; exact funext fun q => chartInr_apply q
  have e2 : (fun p : M' => readVF (chartInr φ : OpenPartialHomeomorph (M ⊕ M') ℂ) ξ (Sum.inr p)) =
      readVF φ fun q => ξ (Sum.inr q) := funext fun p => by rw [readVF, e1]; rfl
  rw [e1, dC_inr, e2] at h1
  exact h1

/-- The restrictions of an antilinear field. -/
def Omega01.inl (A : Omega01 (k.sum k')) : Omega01 k :=
  Omega01.mk (fun q => A.val (Sum.inl q)) (smoothField_sum.1 A.smooth).1 fun q v => A.anti (Sum.inl q) v

/-- The restrictions of an antilinear field. -/
def Omega01.inr (A : Omega01 (k.sum k')) : Omega01 k' :=
  Omega01.mk (fun q => A.val (Sum.inr q)) (smoothField_sum.1 A.smooth).2 fun q v => A.anti (Sum.inr q) v

end Sum

/-! ## 2. The sphere -/

lemma arithGenus_sphere3 : sphere3.arithGenus = 0 := by
  classical
  haveI : ConnectedSpace sphere3.S := (inferInstance : ConnectedSpace S2)
  have hsc : SimplyConnectedSpace S2 := p1so_simplyConnected
  have hc : ∀ x : sphere3.S, connectedComponent x = univ := fun x => PreconnectedSpace.connectedComponent_eq_univ x
  haveI : Subsingleton (ConnectedComponents sphere3.S) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    exact ConnectedComponents.coe_eq_coe.2 ((hc a).trans (hc b).symm)
  have h0 : ∀ p : sphere3.S, NodalSurface.genusOf (connectedComponent p) (compBase sphere3 p) = 0 := fun p => by
    have h1 : SimplyConnectedSpace (connectedComponent p) := by
      rw [hc p]
      exact ((Homeomorph.Set.univ S2).toHomotopyEquiv.simplyConnectedSpace : SimplyConnectedSpace (univ : Set S2))
    have : Subsingleton (FundamentalGroup (connectedComponent p) (compBase sphere3 p)) := inferInstance
    have : Subsingleton (Additive (Abelianization (FundamentalGroup (connectedComponent p) (compBase sphere3 p)))) :=
      (QuotientGroup.mk_surjective (s := commutator
        (FundamentalGroup (connectedComponent p) (compBase sphere3 p)))).subsingleton
    rw [NodalSurface.genusOf, finrank_zero_of_subsingleton]
  have e : sphere3.nodes.ncard = 0 := ncard_empty _
  rw [NodalSurface.arithGenus, e]
  have : Unique (ConnectedComponents sphere3.S) :=
    { default := ConnectedComponents.mk (zeroS : S2), uniq := fun a => Subsingleton.elim _ _ }
  rw [finsum_unique]
  have := h0 (default : ConnectedComponents sphere3.S).out
  rw [show (NodalSurface.genusOf (connectedComponent (default : ConnectedComponents sphere3.S).out)
    ⟨(default : ConnectedComponents sphere3.S).out, mem_connectedComponent⟩) = 0 from this]
  norm_num

lemma hasStableComponents_sphere {Z : Set S2} (hZ : Z.ncard = 3) : HasStableComponents sphere3 Z := by
  haveI : ConnectedSpace sphere3.S := (inferInstance : ConnectedSpace S2)
  intro x h
  have hc : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  have hn : sphere3.nodalPts = ∅ := by
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨e, he, -⟩
    exact he
  have e : ((Z ∪ sphere3.nodalPts : Set sphere3.S) ∩ connectedComponent x) = Z := by
    rw [hn, hc, inter_univ]; exact union_empty Z
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · rw [e] at h; exact absurd (hZ ▸ h) (by norm_num)
  · rw [e] at h
    have h1 : Z.ncard = 0 := (congrArg (fun S : Set S2 => S.ncard) h).trans (ncard_empty _)
    omega

lemma field_sphere_eq_zero {Z : Set S2} (hZ : Z.ncard = 3) {V : S2 → E2} (hV : V ∈ Gamma0 Z)
    (hd : IsDbar jStd V (0 : Omega01 (jStd : AlmostComplexStructure E2 S2)).val) : V = 0 := by
  have hn : nodalPts sphere3 = ∅ := by
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨e, he, -⟩
    exact he
  have e : (Z ∪ nodalPts sphere3 : Set S2) = Z := by rw [hn]; exact union_empty Z
  refine gamma0_isDbar_injective (X := sphere3) (P := Z) (finite_of_ncard_ne_zero (s := Z) (by rw [hZ]; norm_num)) (hasStableComponents_sphere hZ) jStd
    (V := V) ?_ hd
  exact (congrArg (fun S : Set S2 => V ∈ Gamma0 S) e).mpr hV

/-- **`Ω^{0,1}(S²) = ∂̄ Γ₀(Z)`** for three points `Z`. -/
theorem mem_imDbar_sphere {Z : Set S2} (hZ : Z.ncard = 3) (A : Omega01 (jStd : AlmostComplexStructure E2 S2)) :
    A ∈ imDbar jStd Z := by
  have hf : Z.Finite := finite_of_ncard_ne_zero (by omega)
  have h1 := finrank_H1 (X := sphere3) (Z := Z) hf fun ξ hξ h => field_sphere_eq_zero hZ hξ h
  have e : sphere3.nodes.ncard = 0 := ncard_empty _
  haveI := h1.1
  have h2 : finrank ℂ (H1 sphere3.j Z) = 0 := by
    have h2 := h1.2
    rw [e, arithGenus_sphere3] at h2
    have h3 : ((Z.ncard : ℕ) : ℤ) = 3 := by rw [hZ]; rfl
    have h4 := h2.trans (congrArg (fun t : ℤ => t - 3 * (1 + ((0 : ℕ) : ℤ) - 0)) h3)
    norm_num at h4
    exact h4
  have h3 : Subsingleton (H1 sphere3.j Z) := finrank_zero_iff.1 h2
  exact H1.mk_eq_zero.1 (Subsingleton.elim (α := H1 sphere3.j Z) (H1.mk sphere3.j Z A) 0)

/-! ## 3. The family on the surface with the sphere -/

variable {m : ℕ} {X : NodalSurface m} {x : X.S}

variable (x) in
/-- A family of structures on `X`, continued by the standard structure on the sphere. -/
def sumFamily {F : Type} (κ : F → AlmostComplexStructure E2 X.S) (v : F) : AlmostComplexStructure E2 (attach X x).S :=
  (κ v).sum jStd

/-- The operators on the summands give the operator on the surface with the sphere. -/
lemma isDbar_attach (x : X.S) {k : AlmostComplexStructure E2 X.S} {ξ₁ : X.S → E2} {ξ₂ : S2 → E2} {A₁ : Omega01 k} {A₂ : Omega01 jStd}
    (h1 : SmoothVectorField ξ₁) (h2 : SmoothVectorField ξ₂) (h1' : IsDbar k ξ₁ A₁.val) (h2' : IsDbar jStd ξ₂ A₂.val) :
    IsDbar (k.sum jStd) (Sum.elim ξ₁ ξ₂ : X.S ⊕ S2 → E2) (Sum.elim A₁.val A₂.val) := by
  obtain ⟨B, hB⟩ := exists_isDbar (X := attach X x) (k.sum jStd) (ξ := (Sum.elim ξ₁ ξ₂ : X.S ⊕ S2 → E2))
    (smoothVectorField_sum.2 ⟨h1, h2⟩)
  have a1 : A₁.val = fun q => B.val (Sum.inl q) := IsDbar.unique h1' (IsDbar.inl hB)
  have a2 : A₂.val = fun q => B.val (Sum.inr q) := IsDbar.unique (X := sphere3) h2' (IsDbar.inr hB)
  have : (Sum.elim A₁.val A₂.val : X.S ⊕ S2 → E2 →L[ℝ] E2) = B.val := by
    funext q
    rcases q with q | q
    · exact congrFun a1 q
    · exact congrFun a2 q
  rw [this]
  exact hB

variable (x) in
lemma smoothJ_sum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : F → AlmostComplexStructure E2 X.S} {v : F}
    (h : SmoothJ κ v) : SmoothJ (sumFamily x κ) v :=
  smoothFamilyAt_sum h (smoothFamilyAt_const jStd.smooth v)

/-- **Effectivity on the surface with the sphere.** -/
theorem represents_attach {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : F → AlmostComplexStructure E2 X.S}
    (hκ : SmoothJ κ 0) {Z₁ : Set X.S} {Z₂ : Set S2} (hZ₂ : Z₂.ncard = 3) (hrep : Represents Z₁ (ksHalf κ hκ)) :
    Represents (X := attach X x) (Sum.inl '' Z₁ ∪ Sum.inr '' Z₂ : Set (X.S ⊕ S2))
      (ksHalf (sumFamily x κ) (smoothJ_sum x hκ)) := by
  have g1 : ∀ {ξ : X.S ⊕ S2 → E2}, ξ ∈ Gamma0 (Sum.inl '' Z₁ ∪ Sum.inr '' Z₂ : Set (X.S ⊕ S2)) →
      (fun q => ξ (Sum.inl q)) ∈ Gamma0 Z₁ ∧ (fun q => ξ (Sum.inr q)) ∈ Gamma0 Z₂ := fun {ξ} h =>
    ⟨⟨(smoothVectorField_sum.1 h.1).1, fun q hq => h.2 _ (Or.inl ⟨q, hq, rfl⟩)⟩,
      ⟨(smoothVectorField_sum.1 h.1).2, fun q hq => h.2 _ (Or.inr ⟨q, hq, rfl⟩)⟩⟩
  refine ⟨fun V hV hd => ?_, fun e he => ?_, fun A => ?_⟩
  · have h1 := hrep.ker _ (g1 hV).1 (IsDbar.inl hd)
    have h2 := field_sphere_eq_zero hZ₂ (g1 hV).2 (IsDbar.inr hd)
    funext q
    rcases q with q | q
    · exact congrFun h1 q
    · exact congrFun h2 q
  · obtain ⟨ξ, hξ, hd⟩ := he
    exact hrep.inj e ⟨_, (g1 hξ).1, IsDbar.inl hd⟩
  · obtain ⟨e, ξ₁, hξ₁, h1⟩ := hrep.surj (Omega01.inl (k := κ 0) (k' := jStd) A)
    obtain ⟨ξ₂, hξ₂, h2⟩ := mem_imDbar_sphere hZ₂ (Omega01.inr (k := κ 0) (k' := jStd)
      (A - ksHalf (sumFamily x κ) (smoothJ_sum x hκ) e))
    refine ⟨e, Sum.elim ξ₁ ξ₂, ⟨smoothVectorField_sum.2 ⟨hξ₁.1, hξ₂.1⟩, ?_⟩, ?_⟩
    · rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact hξ₁.2 q hq
      · exact hξ₂.2 q hq
    · have h3 := isDbar_attach x hξ₁.1 hξ₂.1 h1 h2
      refine (congrArg (IsDbar (sumFamily x κ 0) (Sum.elim ξ₁ ξ₂ : X.S ⊕ S2 → E2)) ?_).mp h3
      funext q
      rcases q with q | q
      · rfl
      · rfl

/-- The points `∞, 0, 1` of the sphere. -/
def threePts : Set S2 := {inftyS, zeroS, zetaS.symm 1}

lemma ncard_threePts : threePts.ncard = 3 := by
  have h1 : zetaS.symm 1 ≠ inftyS := mem_zetaS_source.1 (zetaS.map_target (mem_univ _))
  have h2 : zetaS.symm 1 ≠ zeroS := fun h => by
    have := congrArg zetaS h
    rw [zetaS_symm_apply, zetaS_zeroS] at this
    exact one_ne_zero this
  exact ncard_eq_three.2 ⟨_, _, _, zeroS_ne_inftyS.symm, h1.symm, h2.symm, rfl⟩

/-- An effective family of structures on `X` which is constant near the marked and the nodal points. -/
lemma exists_effective_family (X : NodalSurface m) {P : Set X.S} (hPf : P.Finite) (hPd : Disjoint P (nodalPts X))
    (hst : HasStableComponents X P) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (κ : F → AlmostComplexStructure E2 X.S) (hκ : ∀ᶠ v in 𝓝 (0 : F), SmoothJ κ v) (U : Set X.S),
      IsOpen U ∧ P ∪ nodalPts X ⊆ U ∧ κ 0 = X.j ∧ Represents (P ∪ nodalPts X) (ksHalf κ hκ.self_of_nhds) ∧
        ∀ᶠ v in 𝓝 (0 : F), ∀ q ∈ U, (κ v).J q = X.j.J q := by
  let α : MarkedSurface Unit := MarkedSurface.ofUnordered X P
  have hα : α.Admissible := MarkedSurface.admissible_ofUnordered X hPf hPd
  have hm : α.marks = P := iUnion_const P
  obtain ⟨𝔡, -, -⟩ := exists_goodDeformation_smallDisk α hα (by rw [hm]; exact hst)
  obtain ⟨U, hUo, hZU, hU⟩ := 𝔡.constant
  have hZ : α.Z = P ∪ nodalPts X := by rw [MarkedSurface.Z, hm]; rfl
  have hV : ∀ᶠ v in 𝓝 (0 : 𝔡.E), v ∈ 𝔡.V := 𝔡.isOpen_V.mem_nhds 𝔡.zero_mem
  letI : NormedSpace ℝ 𝔡.E := NormedSpace.restrictScalars ℝ ℂ 𝔡.E
  haveI : FiniteDimensional ℝ 𝔡.E := FiniteDimensional.trans ℝ ℂ 𝔡.E
  have hκ : ∀ᶠ v in 𝓝 (0 : 𝔡.E), SmoothJ 𝔡.j v := by filter_upwards [hV] with v hv using 𝔡.smooth v hv
  refine ⟨𝔡.E, inferInstance, inferInstance, inferInstance, 𝔡.j, hκ, U, hUo, hZ ▸ hZU, 𝔡.j_zero, ?_,
    hV.mono fun v hv => hU v hv⟩
  have h1 : Represents (X := α.X) α.Z (ksHalf 𝔡.j hκ.self_of_nhds) :=
    represents_ksHalf (fun V hV h => MarkedSurface.dbar_injective hα (by rw [hm]; exact hst) _ hV h) _
      (𝔡.effective 0 𝔡.zero_mem)
  have h2 : Represents (X := X) (Z := α.Z) (ksHalf (X := X) 𝔡.j hκ.self_of_nhds) := ⟨h1.ker, h1.inj, h1.surj⟩
  exact (congrArg (fun S : Set X.S => Represents (X := X) S (ksHalf (X := X) 𝔡.j hκ.self_of_nhds)) hZ).mp h2

/-- **The family on the surface with an attached sphere**: small discs and an effective family of structures which is
constant on the discs and on the sphere. -/
theorem exists_family_attach (X : NodalSurface m) (x : X.S) :
    ∃ (𝒟 : SmallDiskStructure X) (ψ : OpenPartialHomeomorph X.S ℂ) (_ : AttachDisk 𝒟 x ψ) (Z : Set (attach X x).S)
      (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (κ : F → AlmostComplexStructure E2 X.S) (hκ : ∀ᶠ v in 𝓝 (0 : F), SmoothJ (sumFamily x κ) v),
      Z.Finite ∧ nodalPts (attach X x) ⊆ Z ∧ (∀ i, (attach X x).marked i ∈ Z) ∧ κ 0 = X.j ∧ SmoothJ κ 0 ∧
        Represents Z (ksHalf (sumFamily x κ) hκ.self_of_nhds) ∧
        ∀ᶠ v in 𝓝 (0 : F), 𝒟.AgreesOn (κ v) ∧ ∀ q ∈ ψ.symm '' closedBall 0 1, (κ v).J q = X.j.J q := by
  classical
  obtain ⟨𝒟₀⟩ := (inferInstance : Nonempty (SmallDiskStructure X))
  obtain ⟨A, hA, -, hAd, hst⟩ := exists_stable_marking X 𝒟₀
  set P : Set X.S := (A ∪ range X.marked ∪ {x}) \ nodalPts X with hP
  have hPf : P.Finite := ((hA.union (finite_range _)).union (finite_singleton _)).subset sdiff_subset
  have hPd : Disjoint P (nodalPts X) := disjoint_sdiff_left
  have hAP : A ⊆ P := fun q hq => ⟨Or.inl (Or.inl hq), fun h => disjoint_left.1 hAd
    (SmallDiskStructure.mem_union.2 ⟨⟨q, h⟩, SmallDiskStructure.self_mem_cdisk ⟨q, h⟩ zero_le_one⟩) hq⟩
  have hstP : HasStableComponents X P := fun q hq => hst q (IsUnstableOn.anti hq hAP hPf)
  obtain ⟨F, i1, i2, i3, κ, hκ, U, hUo, hZU, hκ0, hrep, hU⟩ := exists_effective_family X hPf hPd hstP
  have hPZ : ∀ q, q ∈ A ∪ range X.marked ∪ {x} → q ∈ P ∪ nodalPts X := fun q hq => by
    by_cases h : q ∈ nodalPts X
    · exact Or.inr h
    · exact Or.inl ⟨hq, h⟩
  have hxU : x ∈ U := hZU (hPZ x (Or.inr rfl))
  -- the discs
  obtain ⟨𝒟, h𝒟⟩ := exists_smallDiskStructure X (N := fun y => U ∩ ({x} \ {y.1})ᶜ) fun y =>
    inter_mem (hUo.mem_nhds (hZU (Or.inr y.2)))
      (((finite_singleton x).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  have hcs : ∀ y, 𝒟.cdisk y 1 ⊆ (𝒟.chart y).source := fun y q hq => hq.1
  have hdU : ∀ y, 𝒟.cdisk y 1 ⊆ U := fun y => (hcs y).trans ((h𝒟 y).trans inter_subset_left)
  have hψ : ∃ ψ, AttachDisk 𝒟 x ψ ∧ ψ.symm '' closedBall 0 1 ⊆ U := by
    by_cases h : x ∈ nodalPts X
    · exact ⟨𝒟.chart ⟨x, h⟩, attachDisk_nodal ⟨x, h⟩, fun q hq =>
        hdU ⟨x, h⟩ ((attachDisk_nodal (𝒟 := 𝒟) ⟨x, h⟩).norm_image.1 hq)⟩
    · have hx𝒟 : x ∉ 𝒟.union := fun hx => by
        obtain ⟨y, hy⟩ := SmallDiskStructure.mem_union.1 hx
        exact (h𝒟 y (hcs y hy)).2 ⟨rfl, fun e => h ((show x = y.1 from e) ▸ y.2)⟩
      set C : Set X.S := 𝒟.union ∪ (range X.marked \ {x}) with hC
      have hCc : IsClosed C := SmallDiskStructure.isClosed_union.union ((finite_range _).subset sdiff_subset).isClosed
      have hxC : x ∉ C := fun h => h.elim hx𝒟 fun h => h.2 rfl
      obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := exists_unit_chart (k := X.j) x ((hUo.inter hCc.isOpen_compl).mem_nhds ⟨hxU, hxC⟩)
      have hs : ψ.symm '' closedBall 0 1 ⊆ U ∩ Cᶜ := by
        rintro _ ⟨z, hz, rfl⟩
        exact a5 (ψ.map_target (a4 hz))
      exact ⟨ψ, ⟨⟨a1.smooth, a1.smooth_symm, a1.holo⟩, a2, a3, a4, fun y hy => absurd (hy ▸ y.2) h,
        fun y _ => disjoint_left.2 fun q hq hq' => (hs hq').2 (Or.inl (SmallDiskStructure.mem_union.2 ⟨y, hq⟩)),
        fun i hi hq => (hs hq).2 (Or.inr ⟨mem_range_self i, hi⟩)⟩, hs.trans inter_subset_left⟩
  obtain ⟨ψ, hψ, hψU⟩ := hψ
  have hpt : ∀ q, q ∈ P ∪ nodalPts X →
      attachPt X x q ∈ (Sum.inl '' (P ∪ nodalPts X) ∪ Sum.inr '' threePts : Set (X.S ⊕ S2)) := fun q hq => by
    by_cases h : q = x
    · rw [h, attachPt_self]; exact Or.inr ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · rw [attachPt_of_ne h]; exact Or.inl ⟨q, hq, rfl⟩
  refine ⟨𝒟, ψ, hψ, (Sum.inl '' (P ∪ nodalPts X) ∪ Sum.inr '' threePts : Set (X.S ⊕ S2)), F, i1, i2, i3, κ,
    hκ.mono fun v hv => smoothJ_sum x hv,
    ((hPf.union (finite_nodalPts X)).image _).union ((finite_of_ncard_ne_zero (by rw [ncard_threePts]; norm_num)).image _),
    ?_, fun i => hpt _ (hPZ _ (Or.inl (Or.inr (mem_range_self i)))), hκ0, hκ.self_of_nhds,
    represents_attach hκ.self_of_nhds ncard_threePts hrep, ?_⟩
  · intro ξ hξ
    rcases nodal_cases x ⟨ξ, hξ⟩ with h | h | ⟨y, h⟩
    · rw [show ξ = Sum.inl x from congrArg Subtype.val h]
      exact Or.inl ⟨x, hPZ x (Or.inr rfl), rfl⟩
    · rw [show ξ = Sum.inr inftyS from congrArg Subtype.val h]
      exact Or.inr ⟨_, Or.inl rfl, rfl⟩
    · rw [show ξ = attachPt X x y.1 from congrArg Subtype.val h]
      exact hpt _ (Or.inr y.2)
  · filter_upwards [hU] with v hv
    exact ⟨fun y q hq => hv q (hdU y hq), fun q hq => hv q (hψU hq)⟩

end GWMemoir.General
