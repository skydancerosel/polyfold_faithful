import GWMemoir.General.RenumberingGoodData
import GWMemoir.General.LiftedCocycle
import GWMemoir.General.CoreSmoothGermsClosed

/-!
# The numbering of the marked points: the good uniformizing families

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1–3.4,
Definition 3.6, Propositions 3.11 and 3.12.

The members of the family of `D^σ` are the members of the family of `D` with the numbering permuted by `σ`.  The
isomorphisms between them are the isomorphisms between the members of the family of `D`.

## Main definitions and results

* **`heq_permutedIso_iff`**: an isomorphism between glued maps with permuted numbering is `f^σ` if and only if it is given by
  the same map as `f`;
* `permutedFamIso`, `unpermutedFamIso`: `f ↦ f^σ` for the members of the families, and its inverse; `permutedFamIso_proj`;
* `act_permuted`: the action of `Aut(α^σ) = Aut(α)` on the parameters; `famIso_permuted`: the canonical isomorphisms;
* **`permutedDomain`**: the domain `O` of a good uniformizing family, for the permuted numbering.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} (σ : Equiv.Perm (Fin m))

theorem permutedIso_unpermutedIso {k : ℕ} {δ₀ : ℝ} {α β : StableMap om m k δ₀}
    (f : StableMap.Iso (permutedMap σ α) (permutedMap σ β)) : permutedIso σ (unpermutedIso σ f) = f := rfl

theorem unpermutedIso_permutedIso {k : ℕ} {δ₀ : ℝ} {α β : StableMap om m k δ₀}
    (f : StableMap.Iso α β) : unpermutedIso σ (permutedIso σ f) = f := rfl

/-! ## 1. Isomorphisms between glued maps -/

section Glue

variable {δ₀ : ℝ} {α α' : StableMap om m 3 δ₀} {𝒟 : SmallDiskStructure α.dom} {𝒟' : SmallDiskStructure α'.dom}
  {L L' : LocalAddition E Q} {ψ : nodalPts α.dom → OpenPartialHomeomorph Q E}
  {ψ' : nodalPts α'.dom → OpenPartialHomeomorph Q E} {β β' : ℝ → ℝ} {c : PlumbingPar α.dom} {c' : PlumbingPar α'.dom}
  {k : AlmostComplexStructure E2 α.dom.S} {k' : AlmostComplexStructure E2 α'.dom.S}
  {η : Section E α.dom} {η' : Section E α'.dom} (h0 : 0 < δ₀) (h1 : δ₀ < 2 * Real.pi) (hβ : IsCutoff β) (hβ' : IsCutoff β')
  (hT : SmallDiskStructure.TorusConstituents α.dom) (hT' : SmallDiskStructure.TorusConstituents α'.dom)
  {hA : GlueAdmissible α 𝒟 L ψ c k η} {hA' : GlueAdmissible α' 𝒟' L' ψ' c' k' η'}
  (hTσ : SmallDiskStructure.TorusConstituents (permutedMap σ α).dom)
  (hTσ' : SmallDiskStructure.TorusConstituents (permutedMap σ α').dom)

/-- Two maps between glued surfaces which agree on the classes of points agree. -/
theorem glued_ext {X Y : NodalSurface m} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {c : PlumbingPar X}
    {c' : PlumbingPar Y} {f g : 𝒟.Glued c → 𝒟'.Glued c'}
    (h : ∀ p p', f (𝒟.proj c p) = 𝒟'.proj c' p' → g (𝒟.proj c p) = 𝒟'.proj c' p') : f = g := by
  funext ζ
  obtain ⟨p, -, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
  obtain ⟨p', -, h'⟩ := GluingRel.exists_rep (G := 𝒟'.plumb c') (f (𝒟.proj c p))
  exact h'.symm.trans (h p p' h'.symm).symm

private theorem heq_permutedIso_iff_aux
    {hB : GlueAdmissible (permutedMap σ α) (renumberedDisks _ (range_permutedMarked σ α.dom) 𝒟) L ψ c k η}
    {hB' : GlueAdmissible (permutedMap σ α') (renumberedDisks _ (range_permutedMarked σ α'.dom) 𝒟') L' ψ' c' k' η'}
    (f : StableMap.Iso (gluedStableMap h0 h1 hβ hT hA) (gluedStableMap h0 h1 hβ' hT' hA'))
    (F : StableMap.Iso (gluedStableMap h0 h1 hβ hTσ hB) (gluedStableMap h0 h1 hβ' hTσ' hB')) :
    HEq F (permutedIso σ f) ↔ ∀ p p', f.φ.φ (𝒟.proj c p) = 𝒟'.proj c' p' →
      F.φ.φ ((renumberedDisks _ (range_permutedMarked σ α.dom) 𝒟).proj c p) =
        (renumberedDisks _ (range_permutedMarked σ α'.dom) 𝒟').proj c' p' := by
  have key : ∀ G : StableMap.Iso (gluedStableMap h0 h1 hβ hTσ hB) (gluedStableMap h0 h1 hβ' hTσ' hB'),
      HEq G (permutedIso σ f) → ∀ p p', f.φ.φ (𝒟.proj c p) = 𝒟'.proj c' p' →
        G.φ.φ ((renumberedDisks _ (range_permutedMarked σ α.dom) 𝒟).proj c p) =
          (renumberedDisks _ (range_permutedMarked σ α'.dom) 𝒟').proj c' p' := by
    intro G h
    have h' : G = permutedIso σ f := eq_of_heq h
    subst h'
    exact fun p p' hp => hp
  refine ⟨key F, fun h => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : StableMap.Iso (gluedStableMap h0 h1 hβ hTσ hB) (gluedStableMap h0 h1 hβ' hTσ' hB'),
      HEq G (permutedIso σ f) :=
    ⟨cast (congrArg₂ StableMap.Iso (gluedStableMap_permuted σ h0 h1 hβ hT hA hTσ hB).symm
      (gluedStableMap_permuted σ h0 h1 hβ' hT' hA' hTσ' hB').symm) (permutedIso σ f), cast_heq _ _⟩
  have h2 : (F.φ.φ : 𝒟.Glued c → 𝒟'.Glued c') = f.φ.φ := (glued_ext h).symm
  have h3 : (G.φ.φ : 𝒟.Glued c → 𝒟'.Glued c') = f.φ.φ := (glued_ext (key G hG)).symm
  have h' : F = G := stableMapIso_ext fun ζ => (congrFun h2 ζ).trans (congrFun h3 ζ).symm
  rw [h']; exact hG

/-- **The isomorphism `f^σ` is given by the same map as `f`**, for all data equal to those with permuted numbering. -/
theorem heq_permutedIso_iff {𝒟σ : SmallDiskStructure (permutedMap σ α).dom} {𝒟σ' : SmallDiskStructure (permutedMap σ α').dom}
    {Lσ Lσ' : LocalAddition E Q} {ψσ : nodalPts α.dom → OpenPartialHomeomorph Q E}
    {ψσ' : nodalPts α'.dom → OpenPartialHomeomorph Q E} {cσ : PlumbingPar α.dom} {cσ' : PlumbingPar α'.dom}
    {kσ : AlmostComplexStructure E2 α.dom.S} {kσ' : AlmostComplexStructure E2 α'.dom.S} {ησ : Section E α.dom}
    {ησ' : Section E α'.dom} (e1 : 𝒟σ = renumberedDisks _ (range_permutedMarked σ α.dom) 𝒟) (e2 : Lσ = L) (e3 : ψσ = ψ)
    (e4 : cσ = c) (e5 : kσ = k) (e6 : ησ = η) (e1' : 𝒟σ' = renumberedDisks _ (range_permutedMarked σ α'.dom) 𝒟') (e2' : Lσ' = L')
    (e3' : ψσ' = ψ') (e4' : cσ' = c') (e5' : kσ' = k') (e6' : ησ' = η')
    {hB : GlueAdmissible (permutedMap σ α) 𝒟σ Lσ ψσ cσ kσ ησ} {hB' : GlueAdmissible (permutedMap σ α') 𝒟σ' Lσ' ψσ' cσ' kσ' ησ'}
    (f : StableMap.Iso (gluedStableMap h0 h1 hβ hT hA) (gluedStableMap h0 h1 hβ' hT' hA'))
    (F : StableMap.Iso (gluedStableMap h0 h1 hβ hTσ hB) (gluedStableMap h0 h1 hβ' hTσ' hB')) :
    HEq F (permutedIso σ f) ↔ ∀ p p', f.φ.φ (𝒟.proj c p) = 𝒟'.proj c' p' → F.φ.φ (𝒟σ.proj cσ p) = 𝒟σ'.proj cσ' p' := by
  subst e1 e2 e3 e4 e5 e6 e1' e2' e3' e4' e5' e6'
  exact heq_permutedIso_iff_aux σ h0 h1 hβ hβ' hT hT' hTσ hTσ' f F

end Glue

/-! ## 2. Isomorphisms between the members of the families -/

open GoodData

section Fam

variable {α α' : StableMap om m 3 (δ 0)} {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
  {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'} (hT : SmallDiskStructure.TorusConstituents α.dom)
  (hT' : SmallDiskStructure.TorusConstituents α'.dom) (hTσ : SmallDiskStructure.TorusConstituents (permutedMap σ α).dom)
  (hTσ' : SmallDiskStructure.TorusConstituents (permutedMap σ α').dom) {q : D.params o hβ} {q' : D'.params o' hβ'}

/-- **`f ↦ f^σ`** for isomorphisms between members of the families. -/
def permutedFamIso (f : StableMap.Iso (fam hT q) (fam hT' q')) :
    StableMap.Iso (fam hTσ (permutedPar σ q)) (fam hTσ' (permutedPar σ q')) :=
  cast (congrArg₂ StableMap.Iso (fam_permutedPar σ hT hTσ q).symm (fam_permutedPar σ hT' hTσ' q').symm) (permutedIso σ f)

theorem heq_permutedFamIso (f : StableMap.Iso (fam hT q) (fam hT' q')) :
    HEq (permutedFamIso σ hT hT' hTσ hTσ' f) (permutedIso σ f) := cast_heq _ _

/-- The inverse of `f ↦ f^σ`. -/
def unpermutedFamIso (F : StableMap.Iso (fam hTσ (permutedPar σ q)) (fam hTσ' (permutedPar σ q'))) :
    StableMap.Iso (fam hT q) (fam hT' q') :=
  unpermutedIso σ (cast (congrArg₂ StableMap.Iso (fam_permutedPar σ hT hTσ q) (fam_permutedPar σ hT' hTσ' q')) F)

theorem permutedFamIso_unpermutedFamIso (F : StableMap.Iso (fam hTσ (permutedPar σ q)) (fam hTσ' (permutedPar σ q'))) :
    permutedFamIso σ hT hT' hTσ hTσ' (unpermutedFamIso σ hT hT' hTσ hTσ' F) = F := by
  refine eq_of_heq ((heq_permutedFamIso σ hT hT' hTσ hTσ' _).trans ?_)
  exact (heq_of_eq (permutedIso_unpermutedIso σ _)).trans (cast_heq _ _)

theorem unpermutedFamIso_permutedFamIso (f : StableMap.Iso (fam hT q) (fam hT' q')) :
    unpermutedFamIso σ hT hT' hTσ hTσ' (permutedFamIso σ hT hT' hTσ hTσ' f) = f := by
  have h : cast (congrArg₂ StableMap.Iso (fam_permutedPar σ hT hTσ q) (fam_permutedPar σ hT' hTσ' q'))
      (permutedFamIso σ hT hT' hTσ hTσ' f) = permutedIso σ f :=
    eq_of_heq ((cast_heq _ _).trans (heq_permutedFamIso σ hT hT' hTσ hTσ' f))
  exact (congrArg (unpermutedIso σ) h).trans (unpermutedIso_permutedIso σ f)

theorem heq_permutedIso_fam_iff (f : StableMap.Iso (fam hT q) (fam hT' q'))
    (F : StableMap.Iso (fam hTσ (permutedPar σ q)) (fam hTσ' (permutedPar σ q'))) :
    HEq F (permutedIso σ f) ↔ ∀ p p', f.φ.φ (pr hT q p) = pr hT' q' p' →
      F.φ.φ (pr hTσ (permutedPar σ q) p) = pr hTσ' (permutedPar σ q') p' :=
  heq_permutedIso_iff σ D.centre.pos (D.centre.lt 0) hβ hβ' hT hT' (hA := glueAdmissible q) (hA' := glueAdmissible q') hTσ hTσ'
    (hB := glueAdmissible (permutedPar σ q)) (hB' := glueAdmissible (permutedPar σ q'))
    (disks_permutedData σ) (addition_permutedData σ) (psi_permutedData σ) (toPlumbing_permutedPar σ q) (str_permutedPar σ q)
    (secOf_permutedPar σ q) (disks_permutedData σ) (addition_permutedData σ) (psi_permutedData σ) (toPlumbing_permutedPar σ q')
    (str_permutedPar σ q') (secOf_permutedPar σ q') f F

/-- **`f^σ` is given by the same map as `f`.** -/
theorem permutedFamIso_proj (f : StableMap.Iso (fam hT q) (fam hT' q')) {p : α.dom.S} {p' : α'.dom.S}
    (h : f.φ.φ (pr hT q p) = pr hT' q' p') :
    (permutedFamIso σ hT hT' hTσ hTσ' f).φ.φ (pr hTσ (permutedPar σ q) p) = pr hTσ' (permutedPar σ q') p' :=
  (heq_permutedIso_fam_iff σ hT hT' hTσ hTσ' f _).1 (heq_permutedFamIso σ hT hT' hTσ hTσ' f) p p' h

end Fam

/-! ## 3. The action of the automorphism group and the domains -/

section Act

variable {α : StableMap om m 3 (δ 0)} (D : GoodData α) (g : StableMap.Iso (permutedMap σ α) (permutedMap σ α))

/-- **The action of `Aut(α^σ) = Aut(α)`** on the parameters. -/
theorem act_permuted (p : D.ParSp 0) : (permutedData σ D).act g p = D.act (unpermutedIso σ g) p := by
  refine (permutedData σ D).ext_par ?_ ?_
  · rfl
  · refine ((permutedData σ D).secOf_act g p).trans ?_
    exact (D.secOf_act (unpermutedIso σ g) p).symm

end Act

section Domain

variable {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom} (hTσ : SmallDiskStructure.TorusConstituents (permutedMap σ α).dom)

/-- A parameter of the family of `D^σ` as a parameter of the family of `D`. -/
def unpermutedPar (q : (permutedData σ D).params (permutedOrder σ o) hβ) : D.params o hβ :=
  ⟨q.1, (mem_params_permuted σ D o hβ q.1).1 q.2⟩

/-- The two parameters are the same triple `(a, v, η)`. -/
theorem val_unpermutedPar (q : (permutedData σ D).params (permutedOrder σ o) hβ) :
    (unpermutedPar σ q).1 = (show D.ParSp 0 from q.1) := Subtype.coe_mk _ _

theorem permutedPar_unpermutedPar (q : (permutedData σ D).params (permutedOrder σ o) hβ) :
    permutedPar σ (unpermutedPar σ q) = q := rfl

theorem permutedPar_smul (g : StableMap.Iso (permutedMap σ α) (permutedMap σ α)) (q : D.params o hβ) :
    permutedPar σ (unpermutedIso σ g • q) = g • permutedPar σ q := Subtype.ext (act_permuted σ D g q.1).symm

private lemma dom_renumbered {X : NodalSurface m} (e : Fin m ↪ X.S) (h : range e = range X.marked) (𝒟 : SmallDiskStructure X)
    (c : PlumbingPar X) (p : X.S) : p ∈ (renumberedDisks e h 𝒟).dom c ↔ p ∈ 𝒟.dom c := Iff.rfl

/-- The points of `S` with a class in `S_a`. -/
theorem mem_dom_permutedPar {q : D.params o hβ} {p : α.dom.S} :
    p ∈ (permutedData σ D).𝒟.dom (gl (permutedPar σ q)).toPlumbing ↔ p ∈ D.𝒟.dom (gl q).toPlumbing := by
  rw [toPlumbing_permutedPar, disks_permutedData]
  exact dom_renumbered _ _ D.𝒟 (gl q).toPlumbing p

private lemma famIso_proj_permuted (g : StableMap.Iso (permutedMap σ α) (permutedMap σ α)) {q q' : D.params o hβ}
    (h' : permutedPar σ q' = g • permutedPar σ q) {p : α.dom.S} (hp : p ∈ D.𝒟.dom (gl q).toPlumbing) :
    (famIso hTσ g h').φ.φ (pr hTσ (permutedPar σ q) p) = pr hTσ (permutedPar σ q') (g.φ.φ p) :=
  famIso_proj hTσ g h' ((mem_dom_permutedPar σ).2 hp)

private lemma permutedFamIso_famIso_proj (g : StableMap.Iso (permutedMap σ α) (permutedMap σ α)) {q q' : D.params o hβ}
    (h : q' = unpermutedIso σ g • q) {p : α.dom.S} (hp : p ∈ D.𝒟.dom (gl q).toPlumbing) :
    (permutedFamIso σ hT hT hTσ hTσ (famIso hT (unpermutedIso σ g) h)).φ.φ (pr hTσ (permutedPar σ q) p) =
      pr hTσ (permutedPar σ q') (g.φ.φ p) :=
  permutedFamIso_proj σ hT hT hTσ hTσ _ (famIso_proj hT (unpermutedIso σ g) h hp)

/-- Every point of `S_a` is the class of a point of `S`. -/
lemma exists_pr_permuted {q : D.params o hβ} (ζ : (fam hTσ (permutedPar σ q)).dom.S) :
    ∃ p ∈ D.𝒟.dom (gl q).toPlumbing, pr hTσ (permutedPar σ q) p = ζ :=
  let ⟨p, hp, e⟩ := exists_pr hTσ ζ; ⟨p, (mem_dom_permutedPar σ).1 hp, e⟩

/-- **The canonical isomorphisms**: `(g_a)^σ = (g^σ)_a`. -/
theorem famIso_permuted (g : StableMap.Iso (permutedMap σ α) (permutedMap σ α)) {q q' : D.params o hβ}
    (h : q' = unpermutedIso σ g • q) (h' : permutedPar σ q' = g • permutedPar σ q) :
    famIso hTσ g h' = permutedFamIso σ hT hT hTσ hTσ (famIso hT (unpermutedIso σ g) h) := by
  refine stableMapIso_ext fun ζ => ?_
  obtain ⟨p, hp, rfl⟩ := exists_pr_permuted σ hTσ ζ
  exact (famIso_proj_permuted σ hTσ g h' hp).trans (permutedFamIso_famIso_proj σ hTσ g h hp).symm

theorem isoCanonical_permuted {q q' : D.params o hβ} (h : IsoCanonical hT q q') :
    IsoCanonical hTσ (permutedPar σ q) (permutedPar σ q') := by
  intro F
  obtain ⟨g, hg, hF⟩ := h (unpermutedFamIso σ hT hT hTσ hTσ F)
  have hg' : permutedPar σ q' = permutedIso σ g • permutedPar σ q :=
    (congrArg (permutedPar σ) hg).trans (permutedPar_smul σ (permutedIso σ g) q)
  refine ⟨permutedIso σ g, hg', fun ζ => ?_⟩
  have h1 : unpermutedFamIso σ hT hT hTσ hTσ F = famIso hT g hg := stableMapIso_ext hF
  have h2 : F = famIso hTσ (permutedIso σ g) hg' := by
    rw [← permutedFamIso_unpermutedFamIso σ hT hT hTσ hTσ F, h1]
    exact (famIso_permuted σ hTσ (permutedIso σ g) hg hg').symm
  rw [← h2]

private lemma canonical_permuted {W : Set (D.ParSp 0)}
    (h : ∀ q q' : D.params o hβ, q.1 ∈ W → q'.1 ∈ W → IsoCanonical hT q q')
    (q q' : (permutedData σ D).params (permutedOrder σ o) hβ) (hq : q.1 ∈ (show Set ((permutedData σ D).ParSp 0) from W))
    (hq' : q'.1 ∈ (show Set ((permutedData σ D).ParSp 0) from W)) : IsoCanonical hTσ q q' := by
  have k1 : (unpermutedPar σ q).1 ∈ W := (congrArg (fun x : D.ParSp 0 => x ∈ W) (val_unpermutedPar σ q)).mpr hq
  have k2 : (unpermutedPar σ q').1 ∈ W := (congrArg (fun x : D.ParSp 0 => x ∈ W) (val_unpermutedPar σ q')).mpr hq'
  have h1 := isoCanonical_permuted σ hTσ (h (unpermutedPar σ q) (unpermutedPar σ q') k1 k2)
  rw [permutedPar_unpermutedPar, permutedPar_unpermutedPar] at h1
  exact h1

private lemma invariant_permuted {W : Set (D.ParSp 0)}
    (h : ∀ g : StableMap.Iso α α, ∀ p ∈ D.params o hβ, p ∈ W → D.act g p ∈ W)
    (g : StableMap.Iso (permutedMap σ α) (permutedMap σ α)) (p : D.ParSp 0)
    (hp : p ∈ (permutedData σ D).params (permutedOrder σ o) hβ) (hW : p ∈ W) :
    (show D.ParSp 0 from (permutedData σ D).act g p) ∈ W :=
  Eq.mpr (congrArg (fun x : D.ParSp 0 => x ∈ W) (act_permuted σ D g p))
    (h (unpermutedIso σ g) p ((mem_params_permuted σ D o hβ p).1 hp) hW)

/-- **The domain `O` of a good uniformizing family**, for the permuted numbering. -/
def permutedDomain (V : D.UniformizingDomain o hβ hT) :
    (permutedData σ D).UniformizingDomain (permutedOrder σ o) hβ hTσ where
  W := V.W
  isOpen := V.isOpen
  zero_mem := V.zero_mem
  invariant := invariant_permuted σ V.invariant
  canonical := canonical_permuted σ hTσ V.canonical

end Domain

/-! ## 4. The regularity of the families of isomorphisms -/

section Germs

variable {X Y : NodalSurface m} {T : Type*} [TopologicalSpace T] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : Fin m ↪ X.S} (h : range e = range X.marked) {e' : Fin m ↪ Y.S} (h' : range e' = range Y.marked)

/-- **Smooth families of isomorphisms do not depend on the numbering.** -/
theorem smoothIsoAt_renumbered {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {θ : T → W} {a : T → GluingPar X}
    {a' : T → GluingPar Y} {φ : ∀ t, 𝒟.Glued (a t).toPlumbing → 𝒟'.Glued (a' t).toPlumbing}
    {ψ : ∀ t, 𝒟'.Glued (a' t).toPlumbing → 𝒟.Glued (a t).toPlumbing} {t₀ : T} (H : SmoothIsoAt 𝒟 𝒟' θ a a' φ ψ t₀) :
    SmoothIsoAt (X := renumberedSurface X e h) (Y := renumberedSurface Y e' h') (renumberedDisks e h 𝒟) (renumberedDisks e' h' 𝒟')
      θ a a' φ ψ t₀ :=
  ⟨H.par, H.par', H.lifts, H.lifts', H.nodes, H.nodes'⟩

end Germs

end GWMemoir.General
