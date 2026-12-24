import GWMemoir.G2C4
import GWMemoir.G2C5

/-!
# The fibre representation and `∂̄_J` for a family of uniformizers with finite groups

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8),
Theorem 4.6 (p. 101), Propositions 4.7, 4.23, 4.25 (pp. 102–121), on the strong bundle of
`GWMemoir.G2C3` and `GWMemoir.G2C4`.

On every chart the Cauchy–Riemann section is given by its values `g_i(q) ∈ L_i(q)`, with
`T_h g_i(s h) = g_j(t h)` for every transition `h ∈ M(Ψ_i, Ψ_j)` (for `i = j` this contains the
invariance under `G_i`), zero at the `J`-holomorphic objects, and only there among the objects with
continuous `∂̄_J` (`G2cSec`).  Then `f(α)`, the vector of `g_i(q)` along the chosen isomorphism
`α → Ψ_i(q)`, is natural, and the fibre representation on the lines `ℝ ∂̄_J L(α)` with
`ι(∂̄_J L(α)) = f(α)` exists.

* `G2cSec Lb J T g`: the conditions on the values; `g2cF`, `g2cF_natural`, `g2cF_zero0`,
  `g2cF_zero1`.
* **`g2cFibRep`**, `g2cFibRep_dbarInDom`; **`g2cPiece_eq`**: the piece of `∂̄_J` on `Ψ̄_i` is
  `q ↦ lift_q(g_i(q))`.
* **`g2c_crProps`**, **`g2c_index`**; for `G2cData`: **`g2cSecOf`**, **`g2c_theorem_1_11`**,
  **`g2c_index_4_6`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.StrongBundle
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The values of the section -/

section Sec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}

/-- **The Cauchy–Riemann section on the charts**: values `g_i(q) ∈ L_i(q)` carried to each other by
the cocycle, zero at the objects with `∂̄_J = 0`, and only there among the objects with continuous
`∂̄_J`. -/
structure G2cSec {C : GroupoidalCategory.{1}} {κ : Type*} {Φ : κ → C.Uniformizer}
    {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} (Lb : StableMapLabel om m k δ C)
    (J : AlmostComplexStructure E Q) (T : G2cCocycle D) (g : ∀ i q, (D i).rep.L q) : Prop where
  /-- `T_h g_i(s h) = g_j(t h)`. -/
  equiv : ∀ i j (h : (Φ i).Trans (Φ j)), T.T i j h (g i h.src) = g j h.tgt
  /-- `g_i` vanishes where `∂̄_J` does. -/
  zero0 : ∀ i q, (Lb.obj ((Φ i).obj q)).dbar J = 0 → g i q = 0
  /-- `∂̄_J` vanishes where `g_i` does, if it is continuous. -/
  zero1 : ∀ i q, g i q = 0 → IsContForm (Lb.obj ((Φ i).obj q)).u ((Lb.obj ((Φ i).obj q)).dbar J) →
    (Lb.obj ((Φ i).obj q)).dbar J = 0

theorem G2cSec.comap {C : GroupoidalCategory.{1}} {κ κ' : Type*} {Φ : κ → C.Uniformizer}
    {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {Lb : StableMapLabel om m k δ C}
    {J : AlmostComplexStructure E Q} {T : G2cCocycle D} {g : ∀ i q, (D i).rep.L q}
    (h : G2cSec Lb J T g) (e : κ' → κ) :
    G2cSec (Φ := fun i => Φ (e i)) (D := fun i => D (e i)) Lb J (T.comap e) fun i => g (e i) :=
  ⟨fun i j => h.equiv (e i) (e j), fun i => h.zero0 (e i), fun i => h.zero1 (e i)⟩

end Sec

/-! ## 2. The fibre representation over a polyfold construction -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q}

variable {C : GCT.{1}} {κ : Type} {Ψ : κ → C.LocalUniformizer}
  (hcov : G1ycCov fun i => (Ψ i).toUniformizer)
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)}
  (T : G2cCocycle (Φ := fun i => (Ψ i).toUniformizer) D)
  (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α)
  (hB : G2cTrans T S hmemS)
  {Lb : StableMapLabel om m k δ C.toGroupoidalCategory} {g : ∀ i q, (D i).rep.L q}
  (hs : G2cSec (Φ := fun i => (Ψ i).toUniformizer) Lb J T g)

local notation "MU" => g2cMu hcov T
local notation "VV" => g2cV hcov T S hmemS hB
local notation "FB" => g2cFb hcov T S hmemS hB
local notation "H339" => g2c_proposition_3_39 hcov T S hmemS hB
local notation "CB" => g2cCover hcov T S hmemS hB

variable (g) in
/-- **The values of `∂̄_J`**: `f(α) = g_i(q)` for the chosen `ψ_α : α → Ψ_i(q)`. -/
def g2cF (α : C.Obj) : g2cFibre hcov (D := D) α := g (g2cH hcov α) (g2cQ hcov α)

include hs in
/-- The vector of `f(α)` along `χ : α → Ψ_j(q)` is `g_j(q)`. -/
theorem g2cIn_F {α : C.Obj} {j : κ} {q : (Ψ j).O} (χ : C.Mor) (h1 : C.toGroupoidStr.src χ = α)
    (h2 : C.toGroupoidStr.tgt χ = (Ψ j).obj q) :
    g2cIn hcov T χ h1 h2 (g2cF hcov g α) = g j q :=
  hs.equiv _ _ ⟨g2cQ hcov α, _, q, _, _⟩

include hs in
/-- **`f` is natural.** -/
theorem g2cF_natural (φ : C.Mor) : (MU).map φ (g2cF hcov g _) = g2cF hcov g _ :=
  g2cIn_F hcov T hs _ _ _

include hs in
theorem g2cF_zero0 (α : C.Obj) : (Lb.obj α).dbar J = 0 → g2cF hcov g α = 0 := fun h =>
  hs.zero0 _ _ ((g2c_dbar_zero_iff Lb J (g2cPsi hcov α) (g2cPsi_src hcov α)
    (g2cPsi_tgt hcov α)).1 h)

include hs in
theorem g2cF_zero1 (α : C.Obj) (h : g2cF hcov g α = 0)
    (hc : IsContForm (Lb.obj α).u ((Lb.obj α).dbar J)) : (Lb.obj α).dbar J = 0 :=
  (g2c_dbar_zero_iff Lb J (g2cPsi hcov α) (g2cPsi_src hcov α) (g2cPsi_tgt hcov α)).2
    (hs.zero1 _ _ h (g2c_isContForm_dbar Lb J (C.toGroupoidStr.inv (g2cPsi hcov α))
      ((C.toGroupoidStr.src_inv _).trans (g2cPsi_tgt hcov α))
      ((C.toGroupoidStr.tgt_inv _).trans (g2cPsi_src hcov α)) hc))

variable (k' : ℕ) (δ' : ℝ)

/-- **The fibre representation**: `dom α = ℝ ∂̄_J L(α)`, `ι(∂̄_J L(α)) = f(α)`. -/
def g2cFibRep : FibreRepresentation om m k δ Lb (VV).toBanachFunctor J k' δ' :=
  lineFibreRepW Lb (VV).toBanachFunctor J (g2cF hcov g) (g2cF_natural hcov T hs)
    (g2cF_zero0 hcov T hs) (g2cF_zero1 hcov T hs) k' δ'

theorem g2cFibRep_dbarInDom : DbarInDom (g2cFibRep hcov T S hmemS hB hs k' δ') :=
  lineFibreRepW_dbarInDom _ _ _ _ _ _ _ k' δ'

theorem g2cFibRep_dbar (α : C.Obj) : (g2cFibRep hcov T S hmemS hB hs k' δ').dbar
    (g2cFibRep_dbarInDom hcov T S hmemS hB hs k' δ') α = g2cF hcov g α :=
  lineFibreRepW_dbar Lb (VV).toBanachFunctor J (g2cF hcov g) (g2cF_natural hcov T hs)
    (g2cF_zero0 hcov T hs) (g2cF_zero1 hcov T hs) k' δ' α

local notation "ιM" => g2cFibRep hcov T S hmemS hB hs k' δ'
local notation "hdM" => g2cFibRep_dbarInDom hcov T S hmemS hB hs k' δ'

include hs in
/-- `Ψ̄_i(lift_q(g_i(q))) = (Ψ_i(q), f(Ψ_i(q)))`. -/
theorem g2cObj_lift_g (i : κ) (q : (Ψ i).O) :
    g2cObj hcov T i ((D i).lift q (g i q)) = ⟨(Ψ i).obj q, g2cF hcov g ((Ψ i).obj q)⟩ := by
  rw [g2cObj_of_eq hcov T ((D i).p_lift q _), gwIsoBun_fiber_lift]
  exact congrArg (Sigma.mk _) (hs.equiv _ _ ⟨q, g2cPsi hcov ((Ψ i).obj q), _, _, _⟩)

/-- **The pieces of `∂̄_J`** (memoir p. 101): on `Ψ̄_i` the piece is `q ↦ lift_q(g_i(q))`. -/
theorem g2cPiece_eq (i : (CB).ι) :
    g2cPiece (FB) (H339) (ιM) (hdM) (CB) i = fun q => (D i.down).lift q (g i.down q) := by
  refine funext fun z => ?_
  have hP := modelP_modelSection (ofProposition_3_39 (FB) (H339)) (CB).Ψ ((ιM).dbar (hdM)) ⟨i, z⟩
  have hmk := mk_sigmaLift (Y := fun j => ((CB).Ψ j).1.K) i
    (modelSection (ofProposition_3_39 (FB) (H339)) (CB).Ψ ((ιM).dbar (hdM)) ⟨i, z⟩)
    (congrArg Sigma.fst hP)
  have hobj := bundleModelObj_modelSection (ofProposition_3_39 (FB) (H339)) (CB).Ψ
    ((ιM).dbar (hdM)) ⟨i, z⟩
  rw [← hmk] at hobj
  apply g2cObj_injective hcov T i.down
  refine Eq.trans ?_ (g2cObj_lift_g hcov T hs i.down z).symm
  refine Eq.trans hobj ?_
  exact congrArg (Sigma.mk ((Ψ i.down).obj z)) (g2cFibRep_dbar hcov T S hmemS hB hs k' δ' _)

/-- **`G2cCRProps` on the strong bundle** (memoir Propositions 4.7, 4.23, 4.25, pp. 102–121) from
the sections `q ↦ lift_q(g_i(q))` of the charts. -/
theorem g2c_crProps
    (h47 : ∀ i, Prop_4_7_section (D i).B fun q => (D i).lift q (g i q))
    (hch : ∀ i, ∀ x ∈ (Ψ i).P.smoothSet,
      ChartProps (B := (D i).B) (fun q => (D i).lift q (g i q)) x) :
    G2cCRProps (FB) (H339) (ιM) (hdM) (CB) :=
  g2c_crProps_of_pieces
    (fun i => by rw [g2cPiece_eq hcov T S hmemS hB hs k' δ' i]; exact h47 i.down)
    (fun i x hx => by rw [g2cPiece_eq hcov T S hmemS hB hs k' δ' i]; exact hch i.down x hx)

/-- **Memoir Theorem 4.6, index** (p. 101): the index is `d` if the filling index of every chart
section is `d`. -/
theorem g2c_index {hZ : S.IsZhou} {hE : S.IsEffective} {d : ℕ}
    (hcr : G2cCRProps (FB) (H339) (ιM) (hdM) (CB))
    (hfi : ∀ i, ∀ x ∈ (Ψ i).P.smoothSet,
      Index46FFillerIndex (D i).B (fun q => (D i).lift q (g i q)) x d)
    (o : OrientationRep (g2cSection hZ hE (FB) (H339) (ιM) (hdM) (CB) hcr))
    (ho : o.a = g2cRep hZ hE (FB) (H339) (ιM) (hdM) (CB) hcr) : G2cIndex o d :=
  g2c_index_of_pieces
    (fun i x hx => by rw [g2cPiece_eq hcov T S hmemS hB hs k' δ' i]; exact hfi i.down x hx) o ho

end Rep

/-! ## 3. The family with `G2cData` -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q}

variable {C : GroupoidalCategory.{1}} {κ : Type} [Countable κ] {Φ : κ → C.Uniformizer}
  [∀ i, Nonempty (Φ i).O] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
  [T2Space Λ] {I : G1ycInv Φ Λ}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {T : G2cCocycle D}
  (hH : G2cData I T)
  {Lb : StableMapLabel om m k δ C} {g : ∀ i q, (D i).rep.L q} (hs : G2cSec Lb J T g)
  (k' : ℕ) (δ' : ℝ)

/-- **The fibre representation** for the family. -/
abbrev g2cRepOf : FibreRepresentation om m k δ Lb (g2cBdl hH).toBanachFunctor J k' δ' :=
  g2cFibRep (g2cLU_cov hH.base) (g2cT hH.base T) (g2cS hH.base) (g2cLU_mem' hH.base) (g2c_trans hH)
    (hs.comap Subtype.val) k' δ'

theorem g2cRepOf_dbarInDom : DbarInDom (g2cRepOf hH hs k' δ') :=
  g2cFibRep_dbarInDom (g2cLU_cov hH.base) (g2cT hH.base T) (g2cS hH.base) (g2cLU_mem' hH.base)
    (g2c_trans hH) (hs.comap Subtype.val) k' δ'

/-- **`G2cCRProps` for the family** from Propositions 4.7, 4.23, 4.25 on the charts. -/
theorem g2cCR_family (h47 : ∀ i, Prop_4_7_section (D i).B fun q => (D i).lift q (g i q))
    (hch : ∀ i, ∀ x ∈ (Φ i).P.smoothSet,
      ChartProps (B := (D i).B) (fun q => (D i).lift q (g i q)) x) :
    G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ') (g2cRepOf_dbarInDom hH hs k' δ')
      (g2cBdlC hH) :=
  g2c_crProps _ _ _ _ _ _ k' δ' (fun i => h47 i.1) fun i => hch i.1

/-- **The section `∂̄_J`** of the strong polyfold bundle of the family. -/
abbrev g2cSecOf (hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
      (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH)) :=
  g2cSection (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) (g2cBdlF hH) (g2c_339 hH)
    (g2cRepOf hH hs k' δ') (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH) hcr

/-- **Memoir Theorem 1.11 for the family** (p. 8, Fredholm part): `∂̄_J` is an sc-Fredholm section
with tame germs on the model. -/
theorem g2c_theorem_1_11 (h47 : ∀ i, Prop_4_7_section (D i).B fun q => (D i).lift q (g i q))
    (hch : ∀ i, ∀ x ∈ (Φ i).P.smoothSet,
      ChartProps (B := (D i).B) (fun q => (D i).lift q (g i q)) x) :
    ((ofProposition_3_39 (g2cBdlF hH) (g2c_339 hH)).modelSEP
      (g2cBdlC hH).Ψ).B.IsScFredholmSectionTame (g2cDbar (g2cBdlF hH) (g2c_339 hH)
        (g2cRepOf hH hs k' δ') (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH)) :=
  (g2cCR_theorem_1_11 (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) _ _ _ _ _
    (g2cCR_family hH hs k' δ' h47 hch)).1

/-- **Memoir Theorem 4.6, index, for the family** (p. 101). -/
theorem g2c_index_4_6 {d : ℕ}
    (hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
      (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH))
    (hfi : ∀ i, ∀ x ∈ (Φ i).P.smoothSet,
      Index46FFillerIndex (D i).B (fun q => (D i).lift q (g i q)) x d)
    (o : OrientationRep (g2cSecOf hH hs k' δ' hcr))
    (ho : o.a = g2cRep (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) _ _ _ _ _ hcr) :
    G2cIndex o d :=
  g2c_index _ _ _ _ _ _ k' δ' hcr (fun i => hfi i.1) o ho

end Fam

end GWMemoir
