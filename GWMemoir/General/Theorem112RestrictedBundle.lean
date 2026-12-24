import GWMemoir.General.Theorem112Restriction
import GWMemoir.G2C6

/-!
# Strong bundles and sections over an open part of the orbit space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4, Theorems 1.10, 1.11, 1.12.

Let `C`, `S` and `A` be as in `GWMemoir.General.Theorem112Restriction`, and let a strong bundle over `C` be given by
bundle data `K_i → O_i` over local uniformizers `Ψ_i` with a cocycle.  The data over the `Ψ_i` with values in `A` define a
strong bundle over the full subcategory on `A`; sections given on the charts restrict.

* `SubGCT.dataOn`, `SubGCT.cocycleOn`, `SubGCT.labelOn`: the bundle data, the cocycle and the stable maps.
* **`SubGCT.localDataOn`**: the local strong bundle isomorphisms along the transitions.
* `SubGCT.covOn`: the covering; `SubGCT.secOn`: the sections.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff
open Polyfold Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir.General

namespace SubGCT

/-! ## 1. Bundle data over a uniformizer with values in `A` -/

section Data

universe u

variable {C : GCT.{u}} {A : Set C.Obj} {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The fibres and the action over a uniformizer with values in `A`. -/
def repOn {Ψ : C.toGroupoidalCategory.Uniformizer} (h : ∀ q, Ψ.obj q ∈ A) (R : GwIsoBunRep Ψ F) :
    GwIsoBunRep (corestrictU Ψ h) F where
  L := R.L
  isClosed_L := R.isClosed_L
  act := R.act
  act_one := R.act_one
  act_mul := R.act_mul
  act_mem := R.act_mem

/-- **The bundle data over a uniformizer with values in `A`.** -/
def dataOn {Ψ : C.toGroupoidalCategory.Uniformizer} (h : ∀ q, Ψ.obj q ∈ A) (D : GwIsoBunData Ψ F) :
    GwIsoBunData (corestrictU Ψ h) F where
  rep := repOn h D.rep
  K := D.K
  topK := D.topK
  t2K := D.t2K
  paraK := D.paraK
  p := D.p
  addK := D.addK
  modK := D.modK
  B := D.B
  actK := D.actK
  p_smul := D.p_smul
  isStrongBundleMap_smul := D.isStrongBundleMap_smul
  fiber := D.fiber
  fiber_smul := D.fiber_smul

end Data

/-! ## 2. The cocycle and the local isomorphisms -/

section Family

variable {C : GCT.{1}} {A : Set C.Obj} {κ : Type} {Φ : κ → C.LocalUniformizer}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (D : ∀ i, GwIsoBunData (Φ i).toUniformizer (F i))

variable (A Φ) in
/-- The indices of the uniformizers with values in `A`. -/
def IndexOn : Type := {i : κ // ∀ q, (Φ i).obj q ∈ A}

variable (hA : IsOpen (C.toGroupoidStr.π '' A))

/-- The uniformizers with values in `A`. -/
def famOn (i : IndexOn A Φ) : (C.sub A).LocalUniformizer := corestrict hA (Φ i.1) i.2

/-- The bundle data over them. -/
abbrev famData (i : IndexOn A Φ) : GwIsoBunData (famOn hA i).toUniformizer (F i.1) := dataOn i.2 (D i.1)

/-- A transition of the subcategory as a transition of `C`. -/
def trOf {i j : IndexOn A Φ} (h : (famOn hA i).toUniformizer.Trans (famOn hA j).toUniformizer) :
    (Φ i.1).toUniformizer.Trans (Φ j.1).toUniformizer :=
  trEquiv (famOn hA i).toUniformizer (famOn hA j).toUniformizer h

variable {D}

/-- **The cocycle over the uniformizers with values in `A`.** -/
def cocycleOn (T : G2cCocycle (Φ := fun i => (Φ i).toUniformizer) D) :
    G2cCocycle (Φ := fun i => (famOn hA i).toUniformizer) (famData D hA) where
  T i j h := T.T i.1 j.1 (trOf hA h)
  T_comp i j k a b h v w hvw := by
    refine Eq.trans ?_ (T.T_comp i.1 j.1 k.1 (trOf hA a) (trOf hA b) h v w hvw)
    exact T.T_congr (trEquiv_comp a b h) v v rfl
  T_hat i g q v := T.T_hat i.1 g q v

variable {S : C.PolyfoldConstruction} (hmem : ∀ i, ∃ α, Φ i ∈ S.F α)

include hmem in
theorem famOn_mem (i : IndexOn A Φ) : ∃ α, famOn hA i ∈ (construction hA S).F α := by
  obtain ⟨α, hα⟩ := hmem i.1
  obtain ⟨q, hq⟩ := S.isAt α _ hα
  exact ⟨⟨α, hq ▸ i.2 q⟩, hα⟩

/-- **The local strong bundle isomorphisms along the transitions** restrict to `A`. -/
theorem localDataOn {T : G2cCocycle (Φ := fun i => (Φ i).toUniformizer) D}
    (hloc : ∀ i j a, G2cLocalData T S hmem i j a) (i j : IndexOn A Φ)
    (a : (construction hA S).Tr (mbU (construction hA S) (famOn_mem hA hmem) i)
      (mbU (construction hA S) (famOn_mem hA hmem) j)) :
    G2cLocalData (cocycleOn hA T) (construction hA S) (famOn_mem hA hmem) i j a := by
  let e := trH hA S (mbU (construction hA S) (famOn_mem hA hmem) i)
    (mbU (construction hA S) (famOn_mem hA hmem) j)
  obtain ⟨N, V, V', θ, Θ, hN, ha, hl, h⟩ := hloc i.1 j.1 (e a)
  exact ⟨e ⁻¹' N, V, V', θ, Θ, hN.preimage e.continuous, ha, hl, fun b hb => h (e b) hb⟩

/-- **The uniformizers with values in `A` cover the subcategory**, if the family covers `C` and every member has all
its values in `A` or none. -/
theorem covOn (hcov : G1ycCov fun i => (Φ i).toUniformizer)
    (hconst : ∀ (i : κ) (q q' : (Φ i).O), (Φ i).obj q ∈ A → (Φ i).obj q' ∈ A)
    (hsat : C.toGroupoidStr.IsSaturated A) : G1ycCov fun i => (famOn (Φ := Φ) hA i).toUniformizer := by
  intro a
  obtain ⟨i, q, φ, hs, ht⟩ := hcov (show A from a).1
  have h1 := C.toGroupoidStr.src_mem_iff_tgt_mem_of_isSaturated hsat φ
  rw [hs, ht] at h1
  have h2 : (Φ i).obj q ∈ A := h1.1 (show A from a).2
  refine ⟨⟨i, fun q' => hconst i q q' h2⟩, q, ⟨φ, ?_, ?_⟩, Subtype.ext hs, Subtype.ext ht⟩
  · rw [hs]; exact (show A from a).2
  · rw [ht]; exact h2

variable [∀ i, CompleteSpace (F i)]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}

variable (A) in
/-- The stable maps of the objects of `A`. -/
def labelOn (L : StableMapLabel om m k δ C.toGroupoidalCategory) :
    StableMapLabel om m k δ (C.sub A).toGroupoidalCategory where
  obj a := L.obj (show A from a).1
  iso φ := L.iso (show C.toGroupoidStr.morOn A from φ).1

/-- **A section given on the charts restricts to `A`.** -/
theorem secOn {T : G2cCocycle (Φ := fun i => (Φ i).toUniformizer) D}
    {L : StableMapLabel om m k δ C.toGroupoidalCategory} {J : AlmostComplexStructure E Q}
    {g : ∀ i q, (D i).rep.L q} (h : G2cSec (Φ := fun i => (Φ i).toUniformizer) L J T g) :
    G2cSec (Φ := fun i => (famOn hA i).toUniformizer) (labelOn A L) J (cocycleOn hA T)
      fun i : IndexOn A Φ => g i.1 where
  equiv i j a := h.equiv i.1 j.1 (trOf hA a)
  zero0 i q := h.zero0 i.1 q
  zero1 i q := h.zero1 i.1 q

end Family

end SubGCT

end GWMemoir.General
