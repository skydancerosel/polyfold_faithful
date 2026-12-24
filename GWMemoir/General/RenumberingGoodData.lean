import GWMemoir.General.RenumberingStableMaps

/-!
# Renumbering of the marked points: good data and glued maps

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4, Theorem 1.12
(super-symmetry); §3.1, (3.2), Definition 3.6.

Good data `D` centred at `α` are good data `D^σ` centred at `α^σ`, with the same parameters `(a, v, η)`, and the stable map
of the family of `D^σ` at `q` is `(α_q)^σ`.

## Main definitions and results

* **`permutedData`**: the good data `D^σ`; `parSp_permuted`, `mem_params_permuted`, `permutedPar`: its parameters.
* `ptClass_renumbered`, `secClass_renumbered`: the classes `(k, δ)` do not depend on the numbering.
* `renumberedDisks`, `gluedMap_renumbered`, **`gluedStableMap_permuted`**: gluing and renumbering commute.
* **`fam_permutedPar`**: `(α^σ)_q = (α_q)^σ`.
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

section Data
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} (σ : Equiv.Perm (Fin m)) {α : StableMap om m 3 (δ 0)}

/-- Sections small on the discs. -/
theorem smallOnDisks_permuted {G : GoodDiscs α} {η : Section E α.dom} (h : G.𝒟.SmallOnDisks G.L G.ψ α.u η) :
    (permutedDiscs σ G).𝒟.SmallOnDisks (permutedDiscs σ G).L (permutedDiscs σ G).ψ α.u η where
  charts := ⟨h.charts.1, h.charts.2, h.charts.3, h.charts.4⟩
  affine := h.affine
  map_lt := h.map_lt
  sec_le := h.sec_le

/-- **The good data `D^σ` centred at `α^σ`**: the discs, the atlas, the family of surfaces and the set `U` of sections of `D`. -/
def permutedData (D : GoodData α) : GoodData (permutedMap σ α) where
  toGoodDiscs := permutedDiscs σ D.toGoodDiscs
  A := renumberedAtlas D.A _ (range_permutedMarked σ α.dom)
  centre := isCentre_renumbered _ (range_permutedMarked σ α.dom) D.centre
  neck_eq := D.neck_eq
  neckQ_eq := D.neckQ_eq
  σ := D.σ
  deep := deepNecks_renumbered _ (range_permutedMarked σ α.dom) D.deep
  U := D.U
  isOpen_U := D.isOpen_U
  zero_mem_U := D.zero_mem_U
  invariant_U g v hv := D.invariant_U (unpermutedIso σ g) v hv
  inDomain := D.inDomain
  small v hv := smallOnDisks_permuted σ (D.small v hv)
  slice_U v hv z hz := ⟨isSliceDisc_permuted σ (D.slice_U v hv z hz).1, (D.slice_U v hv z hz).2⟩

/-- The order of the pairs of nodal points. -/
def permutedOrder (o : NodeOrder α.dom) : NodeOrder (permutedMap σ α).dom := ⟨o.fst, o.snd, o.mk_eq⟩

open GWMemoir.Neck (IsCutoff)

/-- The space of the parameters `v`. -/
theorem Vsp_permuted (D : GoodData α) : (permutedData σ D).Vsp = D.Vsp := rfl

/-- The space of the sections `η`. -/
theorem Eu_permuted (D : GoodData α) : (permutedData σ D).Eu = D.Eu := rfl

/-- The space of the pairs `(v, η)`. -/
theorem prod_permuted (D : GoodData α) : (permutedData σ D).Vsp.prod (permutedData σ D).Eu = D.Vsp.prod D.Eu := rfl

/-- **The space of the parameters `(a, v, η)` is the same for `D` and `D^σ`.** -/
theorem parSp_permuted (D : GoodData α) : (permutedData σ D).ParSp = D.ParSp :=
  congrArg (parDom (α.dom.nodes → ℂ)) (prod_permuted σ D)

/-- The parameter `(a, v)`. -/
theorem surfPar_permuted (D : GoodData α) (p : D.ParSp 0) : (permutedData σ D).surfPar p = D.surfPar p := rfl

/-- The set `Σ`. -/
theorem stabFinset_permuted (D : GoodData α) : (permutedData σ D).stabFinset = D.stabFinset := rfl

/-- The inclusion of the constrained sections. -/
theorem incE_permuted (D : GoodData α) : (permutedData σ D).incE = D.incE := rfl

/-- The section `η` of a parameter. -/
theorem secOf_permuted (D : GoodData α) (p : D.ParSp 0) : (permutedData σ D).secOf p = D.secOf p := rfl

/-- The open set of the parameters. -/
theorem parOpen_permuted (D : GoodData α) : (permutedData σ D).parOpen = D.parOpen := rfl

/-- The projection of the splicing. -/
theorem projSec_permuted (D : GoodData α) (β : ℝ → ℝ) (a) (η : Section E α.dom) :
  HolAtlas.projSec (permutedData σ D).A β a η = HolAtlas.projSec D.A β a η := rfl

/-- **The set `O` of parameters of `D^σ` is that of `D`.** -/
theorem mem_params_permuted (D : GoodData α) (o : NodeOrder α.dom) {β : ℝ → ℝ} (hβ : IsCutoff β) (p : D.ParSp 0) :
    p ∈ (permutedData σ D).params (permutedOrder σ o) hβ ↔ p ∈ D.params o hβ := by
  refine ((permutedData σ D).mem_params_iff (permutedOrder σ o) hβ).trans (Iff.trans ?_ (D.mem_params_iff o hβ).symm)
  exact Iff.rfl

/-- The parameter `q` as a parameter of `D^σ`. -/
def permutedPar {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β} (q : D.params o hβ) :
   (permutedData σ D).params (permutedOrder σ o) hβ := ⟨q.1, (mem_params_permuted σ D o hβ q.1).2 q.2⟩

/-- The small disk structure for the first numbering. -/
def unrenumberedDisks {X : NodalSurface m} {e : Fin m ↪ X.S} {h : range e = range X.marked} (𝒟 : SmallDiskStructure (renumberedSurface X e h)) :
    SmallDiskStructure X where
  chart := 𝒟.chart
  hol x := ⟨(𝒟.hol x).smooth, (𝒟.hol x).smooth_symm, (𝒟.hol x).holo⟩
  mem := 𝒟.mem
  zero := 𝒟.zero
  target := 𝒟.target
  disjoint := 𝒟.disjoint
  marked x i := by
    obtain ⟨j, hj⟩ := h.ge (mem_range_self i)
    rw [← hj]; exact 𝒟.marked x j

/-- The condition on constituents of genus one. -/
theorem torusConstituents_renumbered {X : NodalSurface m} (e : Fin m ↪ X.S) (h : range e = range X.marked)
   (hT : SmallDiskStructure.TorusConstituents X) : SmallDiskStructure.TorusConstituents (renumberedSurface X e h) := by
  intro hm 𝒟 c ζ h1 h2 h3
  obtain ⟨p, hp, hp'⟩ := hT hm (unrenumberedDisks 𝒟) c ζ h1 h2 h3
  exact ⟨p, hp, (isUnstableComponent_renumberedSurface h p).2 hp'⟩


section G
variable {X : NodalSurface m} (e : Fin m ↪ X.S) (h : range e = range X.marked) (𝒟 : SmallDiskStructure X)

/-- **The small disk structure** for another numbering. -/
def renumberedDisks : SmallDiskStructure (renumberedSurface X e h) where
  chart := 𝒟.chart
  hol x := ⟨(𝒟.hol x).smooth, (𝒟.hol x).smooth_symm, (𝒟.hol x).holo⟩
  mem := 𝒟.mem
  zero := 𝒟.zero
  target := 𝒟.target
  disjoint := 𝒟.disjoint
  marked x i := by
    obtain ⟨j, hj⟩ := h.le (mem_range_self i)
    have h1 := 𝒟.marked x j
    rw [hj] at h1; exact h1

/-- The gluing relation. -/
theorem plumb_renumbered (c : PlumbingPar X) : (renumberedDisks e h 𝒟).plumb c = 𝒟.plumb c := rfl

/-- The glued space. -/
theorem glued_renumbered (c : PlumbingPar X) : (renumberedDisks e h 𝒟).Glued c = 𝒟.Glued c := rfl

/-- The glued surface. -/
theorem glueC_S (c : PlumbingPar X) (k) (hk : 𝒟.AgreesOn k) : ((renumberedDisks e h 𝒟).glueC c k hk).S = (𝒟.glueC c k hk).S := rfl

/-- Its complex structure. -/
theorem glueC_j (c : PlumbingPar X) (k) (hk : 𝒟.AgreesOn k) : ((renumberedDisks e h 𝒟).glueC c k hk).j = (𝒟.glueC c k hk).j := rfl

/-- Its nodes. -/
theorem glueC_nodes (c : PlumbingPar X) (k) (hk : 𝒟.AgreesOn k) : ((renumberedDisks e h 𝒟).glueC c k hk).nodes = (𝒟.glueC c k hk).nodes := rfl

/-- **The glued map does not depend on the numbering.** -/
theorem gluedMap_renumbered (c : PlumbingPar X) (β : ℝ → ℝ) (ψ : nodalPts X → OpenPartialHomeomorph Q E) (f : X.S → Q) :
  (renumberedDisks e h 𝒟).gluedMap c β ψ f = 𝒟.gluedMap c β ψ f := rfl

end G

/-- The small disk structure of `D^σ`. -/
theorem disks_permutedDiscs (G : GoodDiscs α) : (permutedDiscs σ G).𝒟 = renumberedDisks _ (range_permutedMarked σ α.dom) G.𝒟 := rfl

/-- The gluing parameter. -/
theorem gl_permutedPar {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β} (q : D.params o hβ) :
   GoodData.gl (permutedPar σ q) = GoodData.gl q := rfl

/-- The structure `j(v)`. -/
theorem str_permutedPar {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β} (q : D.params o hβ) :
   GoodData.str (permutedPar σ q) = GoodData.str q := rfl

section Classes
variable {X : NodalSurface m} {e : Fin m ↪ X.S} (h : range e = range X.marked) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Holomorphic charts do not depend on the numbering. -/
theorem holChart_renumbered {φ : OpenPartialHomeomorph X.S ℂ} : P1soHolChart (renumberedSurface X e h) φ ↔ P1soHolChart X φ :=
  ⟨fun k => ⟨k.smooth, k.smooth_symm, k.holo⟩, fun k => ⟨k.smooth, k.smooth_symm, k.holo⟩⟩

/-- The class `(k, δ)` at a nodal point. -/
theorem nodeClass_renumbered {k : ℕ} {δ : ℝ} {f : X.S → F} {y : X.S} :
    NodeClass (X := renumberedSurface X e h) k δ f y ↔ NodeClass (X := X) k δ f y := by
  constructor
  · rintro ⟨φ, h1, h2⟩; exact ⟨φ, (holChart_renumbered h).1 h1, h2⟩
  · rintro ⟨φ, h1, h2⟩; exact ⟨φ, (holChart_renumbered h).2 h1, h2⟩

/-- The class `(k, δ)` at a point. -/
theorem ptClass_renumbered {k : ℕ} {δ : ℝ} {f : X.S → F} {y : X.S} :
    PtClass (X := renumberedSurface X e h) k δ f y ↔ PtClass (X := X) k δ f y :=
  and_congr Iff.rfl (forall_congr' fun _ => nodeClass_renumbered h)

/-- The class `(k, δ)` of a section. -/
theorem secClass_renumbered {k : ℕ} {δ : ℝ} {u : X.S → Q} {η : Section E X} :
    SecClass (X := renumberedSurface X e h) k δ u η ↔ SecClass (X := X) k δ u η :=
  forall_congr' fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (ptClass_renumbered h))
end Classes

section Glue
variable {δ₀ : ℝ} {α : StableMap om m 3 δ₀} {𝒟 : SmallDiskStructure α.dom} {L : LocalAddition E Q}
  {ψ : nodalPts α.dom → OpenPartialHomeomorph Q E} {β : ℝ → ℝ} {c : PlumbingPar α.dom} {k : AlmostComplexStructure E2 α.dom.S}
  {η : Section E α.dom} (h0 : 0 < δ₀) (h1 : δ₀ < 2 * Real.pi) (hβ : IsCutoff β) (hT : SmallDiskStructure.TorusConstituents α.dom)
  (hA : GlueAdmissible α 𝒟 L ψ c k η)

/-- **Gluing commutes with the change of the numbering.** -/
theorem gluedStableMap_renumbered (e : Fin m ↪ α.dom.S) (h : range e = range α.dom.marked)
    (hT' : SmallDiskStructure.TorusConstituents (renumberedMap α e h).dom)
    (hA' : GlueAdmissible (renumberedMap α e h) (renumberedDisks e h 𝒟) L ψ c k η) (e' : Fin m ↪ (gluedStableMap h0 h1 hβ hT hA).dom.S)
    (h' : range e' = range (gluedStableMap h0 h1 hβ hT hA).dom.marked) (he : ∀ i, e' i = 𝒟.proj c (e i)) :
    gluedStableMap h0 h1 hβ hT' hA' = renumberedMap (gluedStableMap h0 h1 hβ hT hA) e' h' := by
  have : (gluedStableMap h0 h1 hβ hT' hA').dom.marked = e' := by
    ext i; exact (he i).symm
  subst this
  rfl

/-- The glued map of `α^σ` is the glued map with the numbering permuted by `σ`. -/
theorem gluedStableMap_permuted (hT' : SmallDiskStructure.TorusConstituents (permutedMap σ α).dom)
    (hA' : GlueAdmissible (permutedMap σ α) (renumberedDisks _ (range_permutedMarked σ α.dom) 𝒟) L ψ c k η) :
    gluedStableMap h0 h1 hβ hT' hA' = permutedMap σ (gluedStableMap h0 h1 hβ hT hA) :=
  gluedStableMap_renumbered h0 h1 hβ hT hA _ _ hT' hA' _ _ fun _ => rfl

/-- The conditions for the gluing. -/
theorem glueAdmissible_renumbered (e : Fin m ↪ α.dom.S) (h : range e = range α.dom.marked) (hA : GlueAdmissible α 𝒟 L ψ c k η) :
    GlueAdmissible (renumberedMap α e h) (renumberedDisks e h 𝒟) L ψ c k η where
  long := hA.long
  agrees := hA.agrees
  orient := hA.orient
  sec := (secClass_renumbered h).2 hA.sec
  matching := hA.matching
  inDomain := hA.inDomain
  small := ⟨⟨hA.small.charts.1, hA.small.charts.2, hA.small.charts.3, hA.small.charts.4⟩, hA.small.affine, hA.small.map_lt, hA.small.sec_le⟩

/-- Gluing of equal data. -/
theorem gluedStableMap_congr {𝒟' : SmallDiskStructure α.dom} {L' : LocalAddition E Q}
    {ψ' : nodalPts α.dom → OpenPartialHomeomorph Q E} {c' : PlumbingPar α.dom} {k' : AlmostComplexStructure E2 α.dom.S}
    {η' : Section E α.dom} (hA' : GlueAdmissible α 𝒟' L' ψ' c' k' η') (e1 : 𝒟 = 𝒟') (e2 : L = L') (e3 : ψ = ψ') (e4 : c = c')
    (e5 : k = k') (e6 : η = η') : gluedStableMap h0 h1 hβ hT hA = gluedStableMap h0 h1 hβ hT hA' := by
  subst e1 e2 e3 e4 e5 e6; rfl
end Glue

section Args
variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β} (q : D.params o hβ)

/-- The small disk structure of `D^σ`. -/
theorem disks_permutedData : (permutedData σ D).𝒟 = renumberedDisks _ (range_permutedMarked σ α.dom) D.𝒟 := rfl

/-- The gluing parameter in plumbing coordinates. -/
theorem toPlumbing_permutedPar : (GoodData.gl (permutedPar σ q)).toPlumbing = (GoodData.gl q).toPlumbing := rfl

/-- The section. -/
theorem secOf_permutedPar : (permutedData σ D).secOf (permutedPar σ q).1 = D.secOf q.1 := rfl

/-- The charts of `Q` at the nodes. -/
theorem psi_permutedData : (permutedData σ D).ψ = D.ψ := rfl

/-- The exponential map. -/
theorem addition_permutedData : (permutedData σ D).L = D.L := rfl
end Args

/-- **The family of `D^σ` is the family of `D` with permuted numbering**: `(α^σ)_q = (α_q)^σ`. -/
theorem fam_permutedPar {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
   (hT : SmallDiskStructure.TorusConstituents α.dom) (hT' : SmallDiskStructure.TorusConstituents (permutedMap σ α).dom) (q : D.params o hβ) :
   GoodData.fam (D := permutedData σ D) (o := permutedOrder σ o) hT' (permutedPar σ q) = permutedMap σ (GoodData.fam hT q) := by
  refine Eq.trans ?_ (gluedStableMap_permuted σ D.centre.pos (D.centre.lt 0) hβ hT (GoodData.glueAdmissible q) hT'
    (glueAdmissible_renumbered _ (range_permutedMarked σ α.dom) (GoodData.glueAdmissible q)))
  exact gluedStableMap_congr (α := permutedMap σ α) D.centre.pos (D.centre.lt 0) hβ hT' (GoodData.glueAdmissible (permutedPar σ q)) _
    (disks_permutedData σ) (addition_permutedData σ) (psi_permutedData σ) (toPlumbing_permutedPar σ q) (str_permutedPar σ q) (secOf_permutedPar σ q)

end Data

end GWMemoir.General
