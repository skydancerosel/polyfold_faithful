import GWMemoir.G2F2

/-!
# An orientation of `∂̄_J` is determined by its readings over the charts

2021 book, Definition 16.6.5, Theorem 12.5.3.

* `g2fRead`: the reading over the chart `i` of an orientation `o` of `∂̄_J` (Definition 16.6.5)
  whose representative is the model functor.
* `g2fRead_isSectionOr`: it is an orientation of the section over the chart.
* **`g2fRead_ext`**: two orientations of `∂̄_J` on the model with the same readings are equal.  The
  topology of `O_F`, a part of the data in Definition 16.6.5, is unique by Theorem 12.5.3.
* `g2fRead_orRep`: the readings of `g2fOrRep` are the given orientations.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.StrongBundle
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction
open Polyfold.StrongBundle.LocalIso Polyfold.EpStrongBundle

open GroupoidStr (TransitionSet)

section Gen

universe u

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}
  {c : StrongPolyfoldBundle p} {s : FredholmSection c} {a : SectionRep c}

/-- The family `x ↦ o_x` of an orientation with the representative `a`. -/
def g2fOn (o : OrientationRep s) (h : o.a = a) (hF : a.S.A.B.IsScFredholmSection a.F) :
    ∀ x (hs : x ∈ a.S.A.X.PObj.smoothSet), Orx a.F hF x hs := by
  subst h
  exact o.o

variable (hX : a.S.A.X.PObj.IsTame) (hb : a.S.A.X.PObj.AdmitsBumpFunctions)
  (hft : a.S.A.B.IsScFredholmSectionTame a.F)

include hX hb in
/-- It is an orientation in the sense of Definition 6.6.16. -/
theorem g2fOn_isSectionOr (o : OrientationRep s) (h : o.a = a) :
    P1onIsSectionOr hft (g2fOn o h hft.toIsScFredholmSection) := by
  subst h
  have := paracompactSpace_rn_prod o.a.S.A.X.PObj
  have := paracompactSpace_rn_pullback o.a.S.A.B
  have := paracompactSpace_rn_rn_prod o.a.S.A.X.PObj
  have := paracompactSpace_rn_rn_pullback o.a.S.A.B
  refine (isSectionOrientation_iff_continuous hX hb hft hb.hasScPlusSectionsThrough o.o).2 ?_
  rw [← eq_orTopology_of hX hb hft hb.hasScPlusSectionsThrough
    o.isOrientationTopology.isLocalHomeomorph o.isOrientationTopology.propagation]
  exact o.isOrientation.1

include hX hb in
/-- **An orientation of a representative is given by the family `x ↦ o_x`**: the topology of `O_F`
is the one of Theorem 12.5.3. -/
theorem g2fOn_ext (o o' : OrientationRep s) (h : o.a = a) (h' : o'.a = a)
    (e : g2fOn o h hft.toIsScFredholmSection = g2fOn o' h' hft.toIsScFredholmSection) :
    o = o' := by
  obtain ⟨a₁, ha, hF, hsec, t, ht, q, hq⟩ := o
  obtain ⟨a₂, ha', hF', hsec', t', ht', q', hq'⟩ := o'
  change a₁ = a at h
  change a₂ = a at h'
  subst h
  subst h'
  have := paracompactSpace_rn_prod a₂.S.A.X.PObj
  have := paracompactSpace_rn_pullback a₂.S.A.B
  have := paracompactSpace_rn_rn_prod a₂.S.A.X.PObj
  have := paracompactSpace_rn_rn_pullback a₂.S.A.B
  obtain rfl : t = t' :=
    (eq_orTopology_of hX hb hft hsec ht.isLocalHomeomorph ht.propagation).trans
      (eq_orTopology_of hX hb hft hsec ht'.isLocalHomeomorph ht'.propagation).symm
  obtain rfl : q = q' := e
  rfl

end Gen

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q}

variable {C : GroupoidalCategory.{1}} {κ : Type} [Countable κ] {Φ : κ → C.Uniformizer}
  [∀ i, Nonempty (Φ i).O] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
  [T2Space Λ] {I : G1ycInv Φ Λ}

variable {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {T : G2cCocycle D}
  (hH : G2cData I T)
  {Lb : StableMapLabel om m k δ C} {g : ∀ i q, (D i).rep.L q} (hs : G2cSec Lb J T g)
  (k' : ℕ) (δ' : ℝ)
  (hft : ∀ i, (D i).B.IsScFredholmSectionTame (g2fS g i))
  (hX : ∀ i, (Φ i).P.IsTame) (hb : ∀ i, (Φ i).P.AdmitsBumpFunctions)
  (hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
      (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH))

/-- **The reading over the chart `i`** of an orientation of `∂̄_J` on the model functor. -/
def g2fRead (o : OrientationRep (g2cSecOf hH hs k' δ' hcr)) (h : o.a = g2fRepM hH hs k' δ' hcr)
    (i : G2cIx Φ) : ∀ q (hq : q ∈ (Φ i.1).P.smoothSet),
      Orx (g2fS g i.1) (hft i.1).toIsScFredholmSection q hq :=
  g2fMRs hH hs k' δ' hft hb i (g2fOn o h (g2fFF_tame hH hs k' δ' hft).toIsScFredholmSection)

local notation "READ" => g2fRead hH hs k' δ' hft hb hcr

include hX in
/-- The reading is an orientation of the section over the chart. -/
theorem g2fRead_isSectionOr (o : OrientationRep (g2cSecOf hH hs k' δ' hcr))
    (h : o.a = g2fRepM hH hs k' δ' hcr) (i : G2cIx Φ) :
    P1onIsSectionOr (hft i.1) ((READ) o h i) :=
  p1zbRs_isSectionOr (fun i : ULift.{1} (G2cIx Φ) => (D i.down.1).B)
    (fun _ => Classical.arbitrary _) (g2fFF_eq hH hs k' δ') (g2fFF_tame hH hs k' δ' hft)
    (fun i => hft i.down.1) (g2fMX_tame hH hX) (g2fMX_bump hH hb) (fun i => hX i.down.1)
    (fun i => hb i.down.1) (ULift.up i)
    (g2fOn_isSectionOr (a := g2fRepM hH hs k' δ' hcr) (g2fMX_tame hH hX) (g2fMX_bump hH hb)
      (g2fFF_tame hH hs k' δ' hft) o h)

include hX in
/-- **An orientation of `∂̄_J` on the model is determined by its readings over the charts.** -/
theorem g2fRead_ext (o o' : OrientationRep (g2cSecOf hH hs k' δ' hcr))
    (h : o.a = g2fRepM hH hs k' δ' hcr) (h' : o'.a = g2fRepM hH hs k' δ' hcr)
    (e : ∀ i, (READ) o h i = (READ) o' h' i) : o = o' :=
  g2fOn_ext (a := g2fRepM hH hs k' δ' hcr) (g2fMX_tame hH hX) (g2fMX_bump hH hb)
    (g2fFF_tame hH hs k' δ' hft) o o' h h' (g2fMRs_ext hH hs k' δ' hft hb e)

variable {o : ∀ i q (hs : q ∈ (Φ i).P.smoothSet), Orx (g2fS g i) (hft i).toIsScFredholmSection q hs}
  (ho : ∀ i, P1onIsSectionOr (hft i) (o i))
  (hG : G2fGrp (fun i => (hft i).toIsScFredholmSection)
    (fun i => (hb i).hasScPlusSectionsThrough) o)
  (hA : ∀ i j, i ≠ j → G2fAgr I T (fun i => (hft i).toIsScFredholmSection)
      (fun i => (hb i).hasScPlusSectionsThrough) o i j ∨
    G2fAgr I T (fun i => (hft i).toIsScFredholmSection)
      (fun i => (hb i).hasScPlusSectionsThrough) o j i)

/-- The readings of `g2fOrRep` are the given orientations. -/
theorem g2fRead_orRep (h : (g2fOrRep hH hs k' δ' hft hX hb hcr o ho hG hA).a =
      g2fRepM hH hs k' δ' hcr) (i : G2cIx Φ) :
    (READ) (g2fOrRep hH hs k' δ' hft hX hb hcr o ho hG hA) h i = o i.1 :=
  g2fOrRep_read hH hs k' δ' hft hX hb ho hG hA i

end Fam

end GWMemoir
