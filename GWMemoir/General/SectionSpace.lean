import GWMemoir.General.HolAtlas
import GWMemoir.AtlasIndSec

/-!
# The section spaces `H^{3,δ₀}_c(S, u^*TQ)` and `E_u` of a nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1: the space of the
sections along `u` with matching asymptotic constants at the nodes and its semi-norms (p. 66), the
subspace `E_u` of the linear constraints (p. 68), and the action of an isomorphism `g` with
`u ∘ g = u` (Definition 3.11).

The surface has any number of nodes and `Q` is arbitrary.  The semi-norms are those of a holomorphic
atlas `A : HolAtlas X u`; a section is its tuple of local representatives in `A.blocks δ h0 hmono`.
The sections are the continuous ones with equal values at the two points of each nodal pair
(`IsContSection`, `IsMatchingSection`; both do not refer to an atlas).

## Main definitions

* `HolAtlas.sectionsSub A δ h0 hmono`: the tuples which represent a continuous matching section.
* `HolAtlas.sectionSpace A δ h0 hmono`: its closure (equal to it, `SectionSpaceComplete.lean`);
  `HolAtlas.sectionScale` with levels `sectionSpace ∩ blocks_m`.
* `HolAtlas.SectionsDense`, `HolAtlas.sectionSc`: the sc-Banach space, given that the smooth points
  are dense in every level.
* `HolAtlas.constraintsSub`, `HolAtlas.constraintSpace`, `HolAtlas.constraintSc`: `E_u`.

## Main results

* `HolAtlas.IsRep.unique`: a section has at most one tuple of representatives.
* `HolAtlas.IsRep.add`, `HolAtlas.IsRep.smul`, `HolAtlas.isRep_zero`: the relation is linear.
* `HolAtlas.sectionSpace_eq`, `HolAtlas.mem_sectionScale_iff`: if the set of representatives is
  closed, level `m` consists of the sections with representatives in `H^{3+m,δ_m}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace HolAtlas

variable (A : HolAtlas (E := E) X u)

/-! ## 1. The representatives are linear in the section -/

/-- The differential `Tψ(q) : T_qQ → E` of a chart of `Q`, as a linear map of the model space
(`TangentSpace` is `E`). -/
def rd (ψ : OpenPartialHomeomorph Q E) (q : Q) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ q

lemma discRep_apply (i : A.ι) (k : Fin (finrank ℝ E)) (η : Section E X) (p : ℝ × ℝ) :
    A.discRep i k η p =
      discCut p * crd k (rd (A.discQ i) (u (A.discPt i p)) (η (A.discPt i p))) := rfl

lemma neckConst_eq (x : nodalPts X) (k : Fin (finrank ℝ E)) (η : Section E X) :
    A.neckConst x k η = crd k (rd (A.neckQ x) (u x.1) (η x.1)) := rfl

lemma neckRep_apply (x : nodalPts X) (k : Fin (finrank ℝ E)) (η : Section E X) (p : ℝ × ℝ) :
    A.neckRep x k η p = Real.smoothTransition p.1 *
      (crd k (rd (A.neckQ x) (u (A.neckPt x p)) (η (A.neckPt x p))) - A.neckConst x k η) := rfl

lemma discRep_add (i : A.ι) (k : Fin (finrank ℝ E)) (η η' : Section E X) :
    A.discRep i k (η + η') = A.discRep i k η + A.discRep i k η' := by
  funext p; simp only [discRep_apply, Pi.add_apply, map_add, mul_add]

lemma discRep_smul (i : A.ι) (k : Fin (finrank ℝ E)) (c : ℝ) (η : Section E X) :
    A.discRep i k (c • η) = c • A.discRep i k η := by
  funext p; simp only [discRep_apply, Pi.smul_apply, map_smul, smul_eq_mul]; ring

lemma neckConst_add (x : nodalPts X) (k : Fin (finrank ℝ E)) (η η' : Section E X) :
    A.neckConst x k (η + η') = A.neckConst x k η + A.neckConst x k η' := by
  simp only [neckConst_eq, Pi.add_apply, map_add]

lemma neckConst_smul (x : nodalPts X) (k : Fin (finrank ℝ E)) (c : ℝ) (η : Section E X) :
    A.neckConst x k (c • η) = c * A.neckConst x k η := by
  simp only [neckConst_eq, Pi.smul_apply, map_smul, smul_eq_mul]

lemma neckRep_add (x : nodalPts X) (k : Fin (finrank ℝ E)) (η η' : Section E X) :
    A.neckRep x k (η + η') = A.neckRep x k η + A.neckRep x k η' := by
  funext p; simp only [neckRep_apply, neckConst_add, Pi.add_apply, map_add]; ring

lemma neckRep_smul (x : nodalPts X) (k : Fin (finrank ℝ E)) (c : ℝ) (η : Section E X) :
    A.neckRep x k (c • η) = c • A.neckRep x k η := by
  funext p; simp only [neckRep_apply, neckConst_smul, Pi.smul_apply, map_smul, smul_eq_mul]; ring

lemma discRep_zero (i : A.ι) (k : Fin (finrank ℝ E)) :
    A.discRep i k (0 : Section E X) = 0 := by
  simpa using A.discRep_smul i k 0 0

lemma neckConst_zero (x : nodalPts X) (k : Fin (finrank ℝ E)) :
    A.neckConst x k (0 : Section E X) = 0 := by
  simpa using A.neckConst_smul x k 0 0

lemma neckRep_zero (x : nodalPts X) (k : Fin (finrank ℝ E)) :
    A.neckRep x k (0 : Section E X) = 0 := by
  simpa using A.neckRep_smul x k 0 0

variable {A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma isRep_zero : IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (0 : Section E X) 0 := by
  refine ⟨fun i k => ?_, fun x k => ⟨(A.neckConst_zero x k).symm, ?_⟩⟩
  · rw [discRep_zero]; exact val_zero_ae (k := 3) (hd := Neck.δ_nonneg δ h0 hmono 0)
  · rw [neckRep_zero]; exact val_zero_ae (k := 3) (hd := Neck.δ_nonneg δ h0 hmono 0)

lemma IsRep.add {η η' : Section E X} {v v' : (A.blocks δ h0 hmono) 0} (h : IsRep η v)
    (h' : IsRep η' v') : IsRep (η + η') (v + v') := by
  refine ⟨fun i k => ?_, fun x k => ⟨?_, ?_⟩⟩
  · rw [discRep_add]
    filter_upwards [val_add_ae (discBlock v i k) (discBlock v' i k), h.1 i k, h'.1 i k]
      with p h1 h2 h3
    exact h1.trans (by rw [h2, h3]; rfl)
  · change (neckBlock v x k).1 + (neckBlock v' x k).1 = _
    rw [(h.2 x k).1, (h'.2 x k).1, neckConst_add]
  · rw [neckRep_add]
    filter_upwards [val_add_ae (neckBlock v x k).2 (neckBlock v' x k).2, (h.2 x k).2,
      (h'.2 x k).2] with p h1 h2 h3
    exact h1.trans (by rw [h2, h3]; rfl)

lemma IsRep.smul {η : Section E X} {v : (A.blocks δ h0 hmono) 0} (h : IsRep η v) (c : ℝ) :
    IsRep (c • η) (c • v) := by
  refine ⟨fun i k => ?_, fun x k => ⟨?_, ?_⟩⟩
  · rw [discRep_smul]
    filter_upwards [val_smul_ae c (discBlock v i k), h.1 i k] with p h1 h2
    exact h1.trans (by rw [h2]; rfl)
  · change c • (neckBlock v x k).1 = _
    rw [(h.2 x k).1, neckConst_smul, smul_eq_mul]
  · rw [neckRep_smul]
    filter_upwards [val_smul_ae c (neckBlock v x k).2, (h.2 x k).2] with p h1 h2
    exact h1.trans (by rw [h2]; rfl)

lemma IsRep.sub {η η' : Section E X} {v v' : (A.blocks δ h0 hmono) 0} (h : IsRep η v)
    (h' : IsRep η' v') : IsRep (η - η') (v - v') := by
  have := h.add (h'.smul (-1))
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this

lemma IsRep.sum {ι' : Type*} (s : Finset ι') {η : ι' → Section E X}
    {v : ι' → (A.blocks δ h0 hmono) 0} (h : ∀ a ∈ s, IsRep (η a) (v a)) :
    IsRep (∑ a ∈ s, η a) (∑ a ∈ s, v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRep_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- **A section has at most one tuple of representatives.** -/
theorem IsRep.unique {η : Section E X} {v w : (A.blocks δ h0 hmono) 0} (h : IsRep η v)
    (h' : IsRep η w) : v = w := by
  refine Prod.ext (funext fun ⟨i, k⟩ => ?_) (funext fun ⟨x, k⟩ => Prod.ext ?_ ?_)
  · exact H_ext_ae ((h.1 i k).trans (h'.1 i k).symm)
  · exact (h.2 x k).1.trans (h'.2 x k).1.symm
  · exact H_ext_ae ((h.2 x k).2.trans (h'.2 x k).2.symm)

/-- A tuple is determined by its blocks. -/
lemma blocks_ext {v w : (A.blocks δ h0 hmono) 0} (h1 : ∀ i k, discBlock v i k = discBlock w i k)
    (h2 : ∀ x k, neckBlock v x k = neckBlock w x k) : v = w :=
  Prod.ext (funext fun ⟨i, k⟩ => h1 i k) (funext fun ⟨x, k⟩ => h2 x k)

/-! ## 2. The space of the sections -/

variable (A δ h0 hmono)

/-- The tuples of local representatives of the continuous sections `η` along `u` with equal values
at the two points of each nodal pair. -/
def sectionsSub : Submodule ℝ ((A.blocks δ h0 hmono) 0) where
  carrier := {v | ∃ η : Section E X, IsContSection u η ∧ IsMatchingSection X η ∧ IsRep η v}
  zero_mem' := ⟨(0 : Section E X), isContSection_zero (u := u), fun _ _ _ => rfl, isRep_zero⟩
  add_mem' := by
    rintro v v' ⟨η, hc, hm, hr⟩ ⟨η', hc', hm', hr'⟩
    refine ⟨η + η', hc.add hc', fun x y hxy => ?_, hr.add hr'⟩
    change (η x : E) + η' x = η y + η' y
    rw [hm x y hxy, hm' x y hxy]
  smul_mem' := by
    rintro c v ⟨η, hc, hm, hr⟩
    refine ⟨c • η, hc.smul c, fun x y hxy => ?_, hr.smul c⟩
    change c • (η x : E) = c • η y
    rw [hm x y hxy]

variable {A δ h0 hmono} in
lemma mem_sectionsSub {v : (A.blocks δ h0 hmono) 0} : v ∈ A.sectionsSub δ h0 hmono ↔
    ∃ η : Section E X, IsContSection u η ∧ IsMatchingSection X η ∧ IsRep η v := Iff.rfl

/-- **`H^{3,δ₀}_c(S, u^*TQ)`** (memoir p. 66), as a closed subspace of the space of the tuples. -/
def sectionSpace : Submodule ℝ ((A.blocks δ h0 hmono) 0) :=
  (A.sectionsSub δ h0 hmono).topologicalClosure

lemma isClosed_sectionSpace :
    IsClosed (A.sectionSpace δ h0 hmono : Set ((A.blocks δ h0 hmono) 0)) :=
  Submodule.isClosed_topologicalClosure _

lemma sectionsSub_le : A.sectionsSub δ h0 hmono ≤ A.sectionSpace δ h0 hmono :=
  Submodule.le_topologicalClosure _

/-- The completeness of the norm of p. 66: the representatives of the sections of class `(3, δ₀)`
form a closed set. -/
def SectionsClosed : Prop :=
  IsClosed (A.sectionsSub δ h0 hmono : Set ((A.blocks δ h0 hmono) 0))

theorem sectionSpace_eq (h : A.SectionsClosed δ h0 hmono) :
    A.sectionSpace δ h0 hmono = A.sectionsSub δ h0 hmono :=
  IsClosed.submodule_topologicalClosure_eq h

/-- The scale of `H^{3,δ₀}_c(S, u^*TQ)`, with levels `sectionSpace ∩ blocks_m`. -/
def sectionScale : ScScale :=
  (A.blocks δ h0 hmono).ofSubspaceScale (A.isClosed_sectionSpace δ h0 hmono)

/-- Level `k` of the scale: the sections with representatives in `H^{3+k,δ_k}`. -/
theorem mem_sectionScale_iff (h : A.SectionsClosed δ h0 hmono) (k : ℕ)
    (v : (A.blocks δ h0 hmono) k) :
    v ∈ (A.blocks δ h0 hmono).levelSub (A.sectionSpace δ h0 hmono) k ↔
      ∃ η : Section E X, IsContSection u η ∧ IsMatchingSection X η ∧
        IsRep η ((A.blocks δ h0 hmono).toBase k v) := by
  rw [ScBanach.mem_levelSub, sectionSpace_eq A δ h0 hmono h]; rfl

/-- The smooth points of `H^{3,δ₀}_c(S, u^*TQ)` are dense in every level. -/
def SectionsDense : Prop := (A.blocks δ h0 hmono).IsScSubspace (A.sectionSpace δ h0 hmono)

/-- **`H^{3,δ₀}_c(S, u^*TQ)` as an sc-Banach space**, given the density of the smooth points. -/
def sectionSc (h : A.SectionsDense δ h0 hmono) : ScBanach := (A.blocks δ h0 hmono).ofSubspace h

/-! ## 3. The linear constraints -/

variable (C : LinearConstraints X E)

/-- The representatives of the sections which satisfy the linear constraints. -/
def constraintsSub : Submodule ℝ ((A.blocks δ h0 hmono) 0) where
  carrier := {v | ∃ η : Section E X, IsContSection u η ∧ IsMatchingSection X η ∧ IsRep η v ∧
    ∀ l, (η (C.pt l) : E) ∈ C.H l}
  zero_mem' := ⟨(0 : Section E X), isContSection_zero (u := u), fun _ _ _ => rfl, isRep_zero,
    fun l => (C.H l).zero_mem⟩
  add_mem' := by
    rintro v v' ⟨η, hc, hm, hr, hH⟩ ⟨η', hc', hm', hr', hH'⟩
    refine ⟨η + η', hc.add hc', fun x y hxy => ?_, hr.add hr', fun l => (C.H l).add_mem (hH l)
      (hH' l)⟩
    change (η x : E) + η' x = η y + η' y
    rw [hm x y hxy, hm' x y hxy]
  smul_mem' := by
    rintro c v ⟨η, hc, hm, hr, hH⟩
    refine ⟨c • η, hc.smul c, fun x y hxy => ?_, hr.smul c, fun l => (C.H l).smul_mem c (hH l)⟩
    change c • (η x : E) = c • η y
    rw [hm x y hxy]

/-- **`E_u = {η ∈ H^{3,δ₀}_c(S, u^*TQ) | η(z) ∈ H_{u(z)}, z ∈ Σ}`** (memoir p. 68). -/
def constraintSpace : Submodule ℝ ((A.blocks δ h0 hmono) 0) :=
  (A.constraintsSub δ h0 hmono C).topologicalClosure

lemma isClosed_constraintSpace :
    IsClosed (A.constraintSpace δ h0 hmono C : Set ((A.blocks δ h0 hmono) 0)) :=
  Submodule.isClosed_topologicalClosure _

theorem constraintsSub_le : A.constraintsSub δ h0 hmono C ≤ A.sectionsSub δ h0 hmono :=
  fun _ ⟨η, hc, hm, hr, _⟩ => ⟨η, hc, hm, hr⟩

/-- `E_u ⊆ H^{3,δ₀}_c(S, u^*TQ)`. -/
theorem constraintSpace_le : A.constraintSpace δ h0 hmono C ≤ A.sectionSpace δ h0 hmono :=
  Submodule.topologicalClosure_mono (A.constraintsSub_le δ h0 hmono C)

/-- The smooth points of `E_u` are dense in every level. -/
def ConstraintsDense : Prop := (A.blocks δ h0 hmono).IsScSubspace (A.constraintSpace δ h0 hmono C)

/-- **`E_u` as an sc-Banach space**, given the density of the smooth points. -/
def constraintSc (h : A.ConstraintsDense δ h0 hmono C) : ScBanach :=
  (A.blocks δ h0 hmono).ofSubspace h

end HolAtlas

end GWMemoir.General
