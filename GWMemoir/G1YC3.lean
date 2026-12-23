import GWMemoir.G1YC2

/-!
# Families of uniformizers with finite groups: the polyfold structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.6, read against the
2021 book, Theorems 19.2.2, 19.5.3, Definition 7.2.1 and Lemma 17.1.15.

* **`g1yc_locallyFaithful`**: a uniformizer which is tangent-faithful at every smooth point is
  locally faithful (smooth points are dense), so local faithfulness need not be checked.
* `g1ycStabEquiv`: the stabilizer of `q` in `G` is the automorphism group of `Ψ(q)`.
* **`G1ycData Φ I`**: the conditions on a family `Φ_i`, `i ∈ κ`, with an invariant `I`:
  covering, the local transition property for `i ≠ j` in one of the two orders, the closure
  condition, point-finiteness, second countability of the `O_i`, tangent-faithfulness at smooth
  points.  `G1ycData.of_shape`: for a finite family, with the closure condition from shapes.
* `G1ycData.H313`, `.hCS`, `.hPF`, `.hTF`, `.hLF`, `.h322`, `.h16`: the hypotheses of
  `memoir_polyfold_structure`.
* **`G1ycData.polyfold`**: the polyfold structure on the orbit space of `C`: the natural topology
  is metrizable, (ZHOU) and effectiveness hold, there is a polyfold class, and the isotropy groups
  of the models and the stabilizers in the charts are the automorphism groups of the objects.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

universe u

/-! ## 1. Faithfulness -/

section Faith

variable {C : GroupoidalCategory.{u}} {Ψ : C.Uniformizer}

/-- **Tangent-faithfulness at the smooth points gives local faithfulness.** -/
theorem g1yc_locallyFaithful (h : ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y) :
    IsLocallyFaithful Ψ := by
  intro g q hq
  obtain ⟨W, hW, hWo, hqW⟩ := mem_nhds_iff.1 hq
  obtain ⟨p, hpW, hp⟩ := Ψ.P.dense_smoothSet.inter_open_nonempty W hWo ⟨q, hqW⟩
  let y : Ψ.P.SmoothLevel := ⟨p, hp⟩
  refine h y g (hW hpW) fun v hv => ?_
  have hvW : v ∈ Ψ.P.tangentPreimage W := by
    change Ψ.P.levelVal 1 (Ψ.P.tangentProj v) ∈ W
    rw [show Ψ.P.tangentProj v = Ψ.P.smoothIncl y 1 from hv]
    exact hpW
  have e := MPolyfold.tangentMap_eqOn_of_eqOn (Ψ.smooth_smul g) Ψ.P.isScSmoothMap_id hWo
    (fun z hz => hW hz) hvW
  rw [MPolyfold.tangentMap_id] at e
  exact e

end Faith

/-! ## 2. Isotropy -/

section Iso

/-- A full and faithful functor of groupoids is an isomorphism on isotropy groups. -/
theorem g1yc_isotropy_equiv {X Y X' Y' : Type u} {G : GroupoidStr X Y} {G' : GroupoidStr X' Y'}
    (F : GroupoidFunctor G G') (hf : F.toFunctor.Full) (hf' : F.toFunctor.Faithful) (x : X) :
    Nonempty (G.Isotropy x ≃* G'.Isotropy (F.obj x)) := by
  let f : G.Isotropy x →* G'.Isotropy (F.obj x) := MonoidHom.mk'
    (fun a => ⟨F.mor a.val, (F.src_mor _).trans (congrArg F.obj a.src_val),
      (F.tgt_mor _).trans (congrArg F.obj a.tgt_val)⟩)
    fun a b => GroupoidStr.Isotropy.ext (F.mor_comp a.val b.val (a.src_val.trans b.tgt_val.symm))
  refine ⟨MulEquiv.ofBijective f ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · exact GroupoidStr.Isotropy.ext ((GroupoidFunctor.faithful_iff F).1 hf' a.val b.val
      (a.src_val.trans b.src_val.symm) (a.tgt_val.trans b.tgt_val.symm)
      (congrArg GroupoidStr.Isotropy.val h))
  · obtain ⟨φ, h1, h2, h3⟩ := (GroupoidFunctor.full_iff F).1 hf x x b.val b.src_val b.tgt_val
    exact ⟨⟨φ, h1, h2⟩, GroupoidStr.Isotropy.ext h3⟩

variable {C : GroupoidalCategory.{u}}

/-- **The stabilizer of `q` in `G` is the automorphism group of `Ψ(q)`**, `g ↦ Ψ(g, q)`. -/
def g1ycStabEquiv (Ψ : C.Uniformizer) (q : Ψ.O) :
    MulAction.stabilizer Ψ.G q ≃* C.toGroupoidStr.Isotropy (Ψ.obj q) :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun g => ⟨Ψ.mor (g.1, q), Ψ.src_mor _,
        (Ψ.tgt_mor _).trans (congrArg Ψ.obj g.2)⟩)
      fun g h => GroupoidStr.Isotropy.ext (by
        have hc : (GroupoidStr.translation Ψ.G Ψ.O).src (g.1, q) =
          (GroupoidStr.translation Ψ.G Ψ.O).tgt (h.1, q) := h.2.symm
        exact Ψ.functor.mor_comp _ _ hc))
    ⟨fun g h e => Subtype.ext (Ψ.mor_eq_mor_iff.1 (congrArg GroupoidStr.Isotropy.val e)),
      fun k => by
        obtain ⟨g, hg, hm⟩ := Ψ.exists_smul_eq_mor k.src_val k.tgt_val
        exact ⟨⟨g, hg⟩, GroupoidStr.Isotropy.ext hm⟩⟩

@[simp]
theorem g1ycStabEquiv_val (Ψ : C.Uniformizer) (q : Ψ.O) (g : MulAction.stabilizer Ψ.G q) :
    (g1ycStabEquiv Ψ q g).val = Ψ.mor (g.1, q) := rfl

end Iso

/-! ## 3. The conditions and the polyfold structure -/

section Main

variable {C : GroupoidalCategory.{1}} {κ : Type*} {Φ : κ → C.Uniformizer}
  {Λ : Type*} [Group Λ] [TopologicalSpace Λ]

/-- **The conditions on a family of uniformizers with finite groups.** -/
structure G1ycData (Φ : κ → C.Uniformizer) (I : G1ycInv Φ Λ) : Prop where
  /-- Every object is isomorphic to an object of some chart. -/
  cov : G1ycCov Φ
  /-- The local transition property, for `i ≠ j` in one of the two orders. -/
  loc : ∀ i j, i ≠ j → G1ycLoc I i j ∨ G1ycLoc I j i
  /-- The closure condition. -/
  closed : G1ycClosed Φ
  /-- The family is point-finite. -/
  pf : G1ycPF Φ
  /-- The charts are second countable. -/
  sc : ∀ i, SecondCountableTopology (Φ i).O
  /-- An isotropy element of a smooth point with `Tg = id` is the identity. -/
  tf : ∀ i (y : (Φ i).P.SmoothLevel), IsTangentFaithfulAt (Φ i) y

/-- **The conditions for a finite family with shapes**: the closure condition follows from locally
compact spaces of shapes and closed relations. -/
theorem G1ycData.of_shape [Finite κ] {I : G1ycInv Φ Λ} (S : G1ycShape Φ)
    [∀ i, WeaklyLocallyCompactSpace (S.B i)]
    (hR : ∀ i j, IsClosed {p : S.B i × S.B j | S.R i j p.1 p.2}) (cov : G1ycCov Φ)
    (loc : ∀ i j, i ≠ j → G1ycLoc I i j ∨ G1ycLoc I j i)
    (sc : ∀ i, SecondCountableTopology (Φ i).O)
    (tf : ∀ i (y : (Φ i).P.SmoothLevel), IsTangentFaithfulAt (Φ i) y) : G1ycData Φ I :=
  ⟨cov, loc, S.closed hR, g1ycPF_of_finite, sc, tf⟩

namespace G1ycData

variable {I : G1ycInv Φ Λ} (D : G1ycData Φ I)

include D

theorem hB : (g1ycUC Φ).HasClassUniformizers := g1ycHB D.cov

theorem loc_all [IsTopologicalGroup Λ] (i j : κ) : G1ycLoc I i j := by
  by_cases h : i = j
  · subst h
    exact .self i
  · exact (D.loc i j h).elim id fun h' => h'.symm

theorem H313 [IsTopologicalGroup Λ] [T2Space Λ] : Theorem_3_13 (g1ycUC Φ) (g1ycCS I) :=
  g1yc_theorem_3_13 D.loc_all

omit D in
theorem hCS [IsTopologicalGroup Λ] : CSClosed (g1ycUC Φ) (g1ycCS I) := g1yc_csClosed

theorem hPF : PointFinite (g1ycUC Φ) := g1yc_pointFinite D.pf

theorem hTF : ∀ (α : C.Obj), ∀ Ψ ∈ (g1ycUC Φ).F α, ∀ y : Ψ.P.SmoothLevel,
    IsTangentFaithfulAt Ψ y := by
  rintro α Ψ ⟨i, rfl, -⟩ y
  exact D.tf i y

theorem hLF : ∀ (α : C.Obj), ∀ Ψ ∈ (g1ycUC Φ).F α, IsLocallyFaithful Ψ := fun α Ψ hΨ =>
  g1yc_locallyFaithful (D.hTF α Ψ hΨ)

theorem h322 (T : (g1ycUC Φ).TransitionData) : Theorem_3_22 (g1ycUC Φ) T :=
  g1yc_theorem_3_22 D.closed T

theorem h16 [Countable κ] (T : (g1ycUC Φ).TransitionData) : Theorem_1_6_sc (g1ycUC Φ) T D.hB :=
  g1yc_theorem_1_6_sc D.cov D.sc T

/-- **The transition data** of Theorem 3.13. -/
def T [IsTopologicalGroup Λ] [T2Space Λ] : (g1ycUC Φ).TransitionData :=
  gwTransitionData D.H313 hCS D.hPF

/-- **The polyfold structure** (memoir Theorem 1.6 through `memoir_polyfold_structure`) for a
countable family of uniformizers with finite groups: the natural topology on the orbit space `|C|`
is metrizable, the construction has (ZHOU) and is effective, there is a polyfold class, the
isotropy group of a model `X_Ψ` at `(i, q)` is the automorphism group of `Ψ_i(q)`, and every
automorphism group is the stabilizer of a point of a chart. -/
theorem polyfold [IsTopologicalGroup Λ] [T2Space Λ] [Countable κ] :
    ∃ (hm : @MetrizableSpace C.OrbitSpace ((basicOf (g1ycUC Φ) D.T).natTop D.hB)),
      (basicOf (g1ycUC Φ) D.T).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf (g1ycUC Φ) D.T).toGCTOfMetrizable D.hB
        hm).toGroupoidStr.OrbitSpace) ∧
      (∀ (ι : Type 1) (Ψ : ι → (BasicConstruction.toPolyfoldConstruction hm).Unif)
        (x : (BasicConstruction.toPolyfoldConstruction hm).ModelObj Ψ),
        Nonempty (((BasicConstruction.toPolyfoldConstruction hm).modelEpGroupoid Ψ).Isotropy x ≃*
          C.toGroupoidStr.Isotropy (show C.Obj from (Ψ x.1).1.obj x.2))) ∧
      ∀ α : C.Obj, ∃ i q, C.toGroupoidStr.Isomorphic α ((Φ i).obj q) ∧
        Nonempty (MulAction.stabilizer (Φ i).G q ≃* C.toGroupoidStr.Isotropy α) := by
  obtain ⟨hm, h1, h2, h3, h4⟩ := memoir_polyfold_structure D.hB D.H313 hCS D.hPF (D.h322 _)
    (D.h16 _) D.hTF D.hLF
  refine ⟨hm, h1, h2, h3, h4, fun ι Ψ x => ?_, fun α => ?_⟩
  · exact g1yc_isotropy_equiv
      ((BasicConstruction.toPolyfoldConstruction hm).modelFunctor Ψ)
      ((BasicConstruction.toPolyfoldConstruction hm).modelFunctor_full Ψ)
      ((BasicConstruction.toPolyfoldConstruction hm).modelFunctor_faithful Ψ) x
  · obtain ⟨i, q, h⟩ := D.cov α
    obtain ⟨φ, hs, ht⟩ := g1yc_iso_symm h
    exact ⟨i, q, h, ⟨(g1ycStabEquiv (Φ i) q).trans (C.toGroupoidStr.isotropyConj φ hs ht)⟩⟩

end G1ycData

end Main

end GWMemoir
