import GWMemoir.General.PatchCover
import GWMemoir.General.CylinderClosedGraph

/-!
# `H^{2,δ₀}(S, Λ^{0,1} ⊗ u^*TQ)` is an sc-Banach space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (p. 51): the levels
`H^{2+n,δ_n}` of the space of the `(0,1)`-forms along a smooth map `u : S → Q` on a nodal surface.

* `Patch.extForm χ G`: the form with the reading `χ G` for a function `G` on the cylinder.
* `HolAtlas.exists_extOp`: the extension is a bounded operator `H^{2+n,δ_n} → ` level `n`.
* **`HolAtlas.formsDense`**: the forms of all classes are dense in every level.
* **`HolAtlas.formSc`**: the sc-Banach space of the forms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}

namespace Patch

variable {a : Patch E u} {k : ℕ} {δ : ℝ} {χ : X.S → ℝ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma smoothNear_smul_id (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ) (y : X.S) :
    SmoothNear (fun z => χ z • ContinuousLinearMap.id ℝ V) y :=
  Eventually.of_forall fun w => (hχ w).smul contMDiffAt_const

lemma PtAt.cut (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ) {f : X.S → V} {y : X.S}
    (hy : y ∈ a.κ.source) (h : a.PtAt k δ f y) : a.PtAt k δ (fun z => χ z • f z) y :=
  h.mul hy (smoothNear_smul_id hχ y)

lemma smul_zero_off {f : X.S → V} : ∀ y ∉ tsupport χ, χ y • f y = 0 := fun y hy => by
  rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

lemma isCompact_tsupport' : IsCompact (tsupport χ) := (isClosed_tsupport χ).isCompact

variable (a JJ χ) in
/-- The form with the reading `χ G`, for a function `G` on the cylinder. -/
def extForm (G : ℝ × ℝ → E) : Form E X := a.formOf JJ fun y => χ y • a.push G y

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ)
  (hχs : tsupport χ ⊆ a.κ.source)

include hu hχ hχs in
theorem formClass_extForm {G : ℝ × ℝ → E} (hG : HalfClass k δ G) (hδ : 0 ≤ δ) :
    FormClass u k δ (a.extForm JJ χ G) :=
  formClass_formOf hu isCompact_tsupport' hχs smul_zero_off
    (fun _ hy => (ptAt_push hG hy).cut hχ hy) hδ

include hu hχ hχs in
theorem isForm_extForm {G : ℝ × ℝ → E} (hG : HalfClass k δ G) :
    IsForm JJ (a.extForm JJ χ G) :=
  isForm_formOf hu isCompact_tsupport' hχs smul_zero_off (k := k) (δ := δ)
    fun _ hy => (ptAt_push hG hy).cut hχ hy

variable (a JJ χ) in
/-- The extension as a linear map. -/
def extFormL : (ℝ × ℝ → E) →ₗ[ℝ] Form E X where
  toFun := a.extForm JJ χ
  map_add' G G' := funext fun y => by
    simp only [extForm, formOf, push, Pi.add_apply]
    split_ifs
    · rw [smul_add, map_add, ← reconL_apply, map_add]; rfl
    · simp
  map_smul' c G := funext fun y => by
    simp only [extForm, formOf, push, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rw [smul_comm, map_smul, ← reconL_apply, map_smul]; rfl
    · simp

/-- The values of the extension depend continuously on the values of the function. -/
lemma continuous_extForm {B : Type*} [TopologicalSpace B] {G : B → ℝ × ℝ → E}
    (hG : ∀ p, Continuous fun b => G b p) (y : X.S) :
    Continuous fun b => a.extForm JJ χ (G b) y := by
  by_cases h : y ∈ a.κ.source ∧ y ∉ nodalPts X
  · have e : ∀ b, a.extForm JJ χ (G b) y = reconL a.κ y (-2 * π * a.κ y) (JJ.J y)
        (rdInv a.ψ (u y) (χ y • G b (a.coord y))) := fun b => by
      rw [extForm, formOf, if_pos h, push_of_mem h.1 h.2]; rfl
    simp only [e]
    exact (reconL _ _ _ _).continuous.comp ((rdInv a.ψ (u y)).continuous.comp
      ((hG _).const_smul _))
  · have e : ∀ b, a.extForm JJ χ (G b) y = 0 := fun b => by rw [extForm, formOf, if_neg h]
    simp only [e]; exact continuous_const

end Patch

namespace HolAtlas

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma halfClass_valAt {k : ℕ} {d : ℝ} (hk : 2 ≤ k) (hd : 0 ≤ d) (t : Fin (finrank ℝ E) → H k hd) :
    HalfClass k d fun p => valAt (E := E) hk hd p t := (cylClass_valAt hk t).half

/-- **The extension operator** `H^{2+n,δ_n}(ℝ × S¹) → ` level `n` of the forms. -/
theorem exists_extOp (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated)
    (a : Patch E u) {χ : X.S → ℝ} (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ)
    (hχs : tsupport χ ⊆ a.κ.source) (n : ℕ) :
    ∃ T : (Fin (finrank ℝ E) → H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) →L[ℝ]
        (A.formBlocks δ h0 hmono) n,
      ∀ t, IsFormRep (a.extForm JJ χ fun p => valAt (Nat.le_add_right 2 n) _ p t) (T t) := by
  have hd := Neck.δ_nonneg δ h0 hmono n
  let L : (Fin (finrank ℝ E) → H (2 + n) hd) →ₗ[ℝ] (ℝ × ℝ → E) :=
    { toFun := fun t p => valAt (Nat.le_add_right 2 n) hd p t
      map_add' := fun t t' => funext fun p => map_add _ t t'
      map_smul' := fun c t => funext fun p => map_smul _ c t }
  exact exists_clm_form (JJ := JJ) hu hA ((a.extFormL JJ χ).comp L)
    (fun y => Patch.continuous_extForm (fun p => (valAt (Nat.le_add_right 2 n) hd p).continuous) y)
    (fun t => Patch.isForm_extForm hu hχ hχs (halfClass_valAt _ hd t))
    fun t => Patch.formClass_extForm hu hχ hχs (halfClass_valAt _ hd t) hd

/-- The value of a tuple of test functions. -/
lemma valAt_toH {k : ℕ} {d : ℝ} (hk : 2 ≤ k) (hd : 0 ≤ d) {φ : Fin (finrank ℝ E) → ℝ × ℝ → ℝ}
    (hφ : ∀ i, IsTest (φ i)) (p : ℝ × ℝ) :
    valAt (E := E) hk hd p (fun i => toH k hd (hφ i)) = ∑ i, φ i p • finBasis ℝ E i := by
  refine valAt_eq (G := fun p => ∑ i, φ i p • finBasis ℝ E i) hk ?_ (fun s t => ?_) (fun i => ?_) p
  · exact continuous_finsetSum _ fun i _ => (hφ i).smooth.continuous.smul continuous_const
  · simp only [(hφ _).smPer.2]
  · refine (val_toH (hφ i)).trans (Eventually.of_forall fun p => ?_)
    exact (coord_sum (E := E) (fun i => φ i p) i).symm

lemma isFormRep_sum {κ : Type*} {n : ℕ} (s : Finset κ) (η : κ → Form E X)
    (w : κ → (A.formBlocks δ h0 hmono) n) (h : ∀ i, IsFormRep (η i) (w i)) :
    IsFormRep (∑ i ∈ s, η i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFormRep_zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

/-- A form is the sum of the extensions of its pieces. -/
lemma sum_extForm (C : CRCover JJ) {ξ : Form E X} (hξ : IsForm JJ ξ) (G : C.ι → ℝ × ℝ → E)
    (hG : ∀ i p, p ∈ (C.a i).dom → G i p = C.ρ i ((C.a i).pt p) • (C.a i).formFun ξ ((C.a i).pt p)) :
    ∑ i, (C.a i).extForm JJ (C.χ i) (G i) = ξ := by
  funext y
  rw [Finset.sum_apply]
  have h1 : ∀ i, (C.a i).extForm JJ (C.χ i) (G i) y = C.ρ i y • ξ y := fun i => by
    rw [← Patch.formOf_smul (C.ρ i) hξ (C.supp_ρ i) y, Patch.extForm]
    by_cases hy : y ∈ (C.a i).κ.source ∧ y ∉ nodalPts X
    · rw [Patch.formOf, Patch.formOf, if_pos hy, if_pos hy, Patch.push_of_mem hy.1 hy.2,
        hG i _ (Patch.coord_mem hy.1 hy.2), Patch.pt_coord hy.1 hy.2]
      congr 2
      by_cases hρ : y ∈ tsupport (C.ρ i)
      · rw [(C.χ_one i y hρ).self_of_nhds, one_smul]
      · rw [image_eq_zero_of_notMem_tsupport hρ, zero_smul, smul_zero]
    · rw [Patch.formOf, Patch.formOf, if_neg hy, if_neg hy]
  simp only [h1, ← Finset.sum_smul, C.sum_ρ, one_smul]

/-- The sums of extensions of test functions are forms of all classes. -/
lemma sum_test_mem (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated) (C : CRCover JJ)
    {φ : C.ι → Fin (finrank ℝ E) → ℝ × ℝ → ℝ} (hφ : ∀ i l, IsTest (φ i l)) {n : ℕ}
    {v : (A.formBlocks δ h0 hmono) n} (hv : IsFormRep
      (∑ i, (C.a i).extForm JJ (C.χ i) fun p => ∑ l, φ i l p • finBasis ℝ E l) v) :
    v ∈ ((A.formBlocks δ h0 hmono).levelSub (A.formSpace JJ δ h0 hmono hu) n : Set _) ∩
      (A.formBlocks δ h0 hmono).smoothLvl n := by
  have hrep : ∀ N, ∃ w' : (A.formBlocks δ h0 hmono) N, IsFormRep
      (∑ i, (C.a i).extForm JJ (C.χ i) fun p => ∑ l, φ i l p • finBasis ℝ E l) w' := fun N => by
    choose T' hT' using fun i => exists_extOp (JJ := JJ) (δ := δ) (h0 := h0) (hmono := hmono) hu hA
      (C.a i).toPatch (C.smooth_χ i) (C.supp_χ i) N
    refine ⟨∑ i, T' i fun l => toH (2 + N) (Neck.δ_nonneg δ h0 hmono N) (hφ i l),
      isFormRep_sum _ _ _ fun i => ?_⟩
    have := hT' i fun l => toH (2 + N) (Neck.δ_nonneg δ h0 hmono N) (hφ i l)
    simpa only [valAt_toH _ _ (hφ i)] using this
  have hform : IsForm JJ
      (∑ i, (C.a i).extForm JJ (C.χ i) fun p => ∑ l, φ i l p • finBasis ℝ E l) := by
    refine Finset.sum_induction _ (IsForm JJ) (fun _ _ h h' => h.add hu h') isForm_zero
      fun i _ => ?_
    have := Patch.isForm_extForm (a := (C.a i).toPatch) (JJ := JJ) hu (C.smooth_χ i) (C.supp_χ i)
      (halfClass_valAt (Nat.le_add_right 2 n) (Neck.δ_nonneg δ h0 hmono n)
        fun l => toH (2 + n) (Neck.δ_nonneg δ h0 hmono n) (hφ i l))
    simpa only [valAt_toH _ _ (hφ i)] using this
  refine ⟨⟨_, hform, isFormRep_toBase.2 hv⟩, (A.formBlocks δ h0 hmono).mem_smoothLvl_iff.2
    fun N => ?_⟩
  obtain ⟨w', hw''⟩ := hrep N
  exact ⟨w', (isFormRep_toBase.2 hw'').unique (isFormRep_toBase.2 hv)⟩

/-- **The forms of all classes are dense in every level.** -/
theorem formsDense (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated)
    (JJ : ComplexAlong (E := E) u) :
    (A.formBlocks δ h0 hmono).IsScSubspace (A.formSpace JJ δ h0 hmono hu) := by
  classical
  refine ⟨isClosed_formSpace hu hA, fun n v hv => ?_⟩
  have hd := Neck.δ_nonneg δ h0 hmono n
  obtain ⟨ξ, hξ, hr⟩ : ∃ ξ : Form E X, IsForm JJ ξ ∧
    IsFormRep ξ ((A.formBlocks δ h0 hmono).toBase n v) := hv
  have hr' := isFormRep_toBase.1 hr
  have hcl := formClass_of_rep hu hA hξ hr'
  obtain ⟨C⟩ := exists_crCover hu.continuous JJ
  -- the pieces
  have hG : ∀ i, CylClass (2 + n) (δ n)
      ((C.a i).pull fun y => C.ρ i y • (C.a i).formFun ξ y) := fun i =>
    Patch.cylClass_pull Patch.isCompact_tsupport' (C.supp_ρ i) Patch.smul_zero_off
      (fun y hy => (Patch.ptAt_formFun hu hξ.anti hcl hy).cut (C.smooth_ρ i) hy) hd
  choose t ht using fun i => fun l => ((hG i).cls (p1wiCo E l)).2
  choose T hT using fun i => exists_extOp (JJ := JJ) (δ := δ) (h0 := h0) (hmono := hmono) hu hA
    (C.a i).toPatch (C.smooth_χ i) (C.supp_χ i) n
  -- the sum of the pieces is `v`
  have hv' : ∑ i, T i (t i) = v := by
    refine IsFormRep.unique (isFormRep_sum _ _ _ fun i => hT i (t i)) ?_
    rw [sum_extForm C hξ _ fun i p hp => ?_]
    · exact hr'
    · rw [valAt_eq _ (hG i).cont (hG i).per (ht i), Patch.pull_of_mem hp]
  -- the approximation
  let Ψ : (C.ι → Fin (finrank ℝ E) → H (2 + n) hd) → (A.formBlocks δ h0 hmono) n :=
    fun w => ∑ i, T i (w i)
  have hΨ : Continuous Ψ :=
    continuous_finsetSum _ fun i _ => (T i).continuous.comp (continuous_apply i)
  let D : Set (H (2 + n) hd) := {x | ∃ (φ : ℝ × ℝ → ℝ) (hφ : IsTest φ), toH (2 + n) hd hφ = x}
  have hD : Dense D := (dense_test (2 + n) hd).mono fun x hx => by
    obtain ⟨φ, hφ, h⟩ := hx; exact ⟨φ, hφ, h.symm⟩
  have hDD : Dense (univ.pi fun _ : C.ι => univ.pi fun _ : Fin (finrank ℝ E) => D) :=
    dense_pi univ fun _ _ => dense_pi univ fun _ _ => hD
  rw [← hv']
  refine map_mem_closure (f := Ψ) hΨ (hDD t) fun w hw => ?_
  choose φ hφ hw' using fun i l => hw i (mem_univ i) l (mem_univ l)
  have hw2 : w = fun i l => toH (2 + n) hd (hφ i l) := funext fun i => funext fun l => (hw' i l).symm
  refine sum_test_mem hu hA C hφ (isFormRep_sum _ _ _ fun i => ?_)
  have := hT i (w i)
  rw [hw2] at this ⊢
  simpa only [valAt_toH _ _ (hφ i)] using this

variable (A δ h0 hmono JJ) in
/-- **`H^{2,δ₀}(S, Λ^{0,1} ⊗ u^*TQ)` as an sc-Banach space**, with the levels `H^{2+n,δ_n}`. -/
def formSc (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated) : ScBanach :=
  (A.formBlocks δ h0 hmono).ofSubspace (formsDense hu hA JJ)

end HolAtlas

end GWMemoir.General
