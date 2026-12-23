import GWMemoir.P1Zf10
import GWMemoir.P1Zf4
import GWMemoir.P1UnA8

/-!
# A topology on the isomorphism classes of stable maps, without a family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179: the natural topology on the
space `Z` of isomorphism classes of stable maps (Definition 3.26, Theorem 1.6), for the maps of
arithmetic genus `0` with three marked points and class `[ℙ¹]`.

`P1zfM ρ` is the set of isomorphism classes of **all** these stable maps (any number of nodes, any
automorphisms), of the weight `δ₀ = p1zfd`.  A set `U` of classes is open if its preimage is open
in every chart of one of the four kinds of the library (smooth maps, one ghost bubble, `D₁₂₃`, the
corners) with radii below the radius functions `ρ`: all centres, all regions of cross-ratios, all
atlases of the smooth chart and all admissible radii are used, and no covering family is mentioned.
This is the natural topology of the memoir with its uniformizers restricted to these four kinds.
**A class which lies on none of these charts is an isolated point** of `P1zfM ρ`
(`p1zf_isOpen_singleton`): there the topology carries no information, and the uniformizers of
Proposition 3.10 at a general stable map would be needed.

* `P1zfAdm ρ D`: the conditions on a family; `p1zf_small_adm`: they hold for families of small size;
* `p1zfπ`: the chart `q ↦ [Ψ_i(q)]`; **`p1zf_isOpenEmbedding_chart`**: an open embedding;
* `p1zfIncl`: the map `|Z_X| → P1zfM ρ`, `[α] ↦ [α]`;
  **`p1zf_isOpenEmbedding_incl`**: it is an open embedding for the natural topology of `Z_X`, so
  the point set of `Z_X` is open and its natural topology is the induced one;
* `p1zf_sol_mem`: the classes of the solutions lie in every `|Z_X|`;
* `p1zf_common_nhd`: for two families the common part of `|Z_X|` and `|Z_Y|` is open in both and
  contains all solutions;
* `p1zf_nhds_indep`: near the points of a family the topology does not depend on `ρ`;
* examples: `p1zf_isOpen_smooth`, `p1zf_nodal_mem_closure`: the classes without nodes form an open
  set, and every nodal class on a chart is a limit of them.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The conditions on a family -/

/-- **The conditions on a family of charts**: radii below `ρ`, local charts at the points without
nodes, `ε_N < d(c₁, c₀)` at the ghost-bubble centres, and objects of genus `0` and class `[ℙ¹]`. -/
structure P1zfAdm (ρ : P1zfRho) {nN nT nC : ℕ} (D : P1GData2 nN nT nC) : Prop where
  ok : P1zfOK ρ D
  charts : P1zfCharts D
  mid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)
  cls : ∀ i q, (p1zfo D i q).dom.arithGenus = 0 ∧ P1soClass (p1zfo D i q).dom (p1zfo D i q).u

lemma P1zfAdm.E {ρ : P1zfRho} {X : P1zfPack} (h : P1zfAdm ρ X.D) : P1zfAdm ρ X.E := X.E_eq ▸ h

/-- **`ρ` is a system of radius functions**: the conditions hold on all families of small size. -/
def P1zfSys (ρ : P1zfRho) : Prop := P1faSmall fun F => P1zfAdm ρ F.D

/-- **There is a system of radius functions.** -/
theorem p1zf_exists_sys : ∃ ρ, P1zfSys ρ := by
  obtain ⟨ρ, h⟩ := p1zf_small_ok
  exact ⟨ρ, (h.and (p1zf_small_charts.and p1zf_small_class)).mono fun F H =>
    ⟨H.1, H.2.1, F.mid, fun i q => H.2.2 i _ (by
      have := ((p1g2Unif F.D i).obj q).2
      exact this)⟩⟩

/-- A chosen system of radius functions. -/
def p1zfRho : P1zfRho := p1zf_exists_sys.choose

theorem p1zf_sys : P1zfSys p1zfRho := p1zf_exists_sys.choose_spec

/-! ## 2. The isomorphism classes -/

/-- **The stable maps of arithmetic genus `0` with three marked points and class `[ℙ¹]`**, any
number of nodes and any automorphisms, of the weight `δ₀`. -/
def P1zfMap : Type 1 :=
  {α : StableMap omS2 3 3 p1zfd // α.dom.arithGenus = 0 ∧ P1soClass α.dom α.u}

/-- Isomorphism of stable maps. -/
def p1zfSetoid : Setoid P1zfMap where
  r α β := Nonempty (StableMap.Iso α.1 β.1)
  iseqv := ⟨fun _ => ⟨StableMap.Iso.refl _⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- **The isomorphism classes of all stable maps** of genus `0` with three marked points and class
`[ℙ¹]`.  The parameter `ρ` enters only through the topology. -/
def P1zfM (_ρ : P1zfRho) : Type 1 := Quotient p1zfSetoid

variable {ρ : P1zfRho}

/-- The class of a stable map. -/
def p1zfCl (ρ : P1zfRho) (α : P1zfMap) : P1zfM ρ := Quotient.mk p1zfSetoid α

lemma p1zfCl_eq {α β : P1zfMap} :
    p1zfCl ρ α = p1zfCl ρ β ↔ Nonempty (StableMap.Iso α.1 β.1) := Quotient.eq (r := p1zfSetoid)

lemma p1zfCl_surj (x : P1zfM ρ) : ∃ α, p1zfCl ρ α = x := Quotient.exists_rep x

/-- **The chart** `q ↦ [Ψ_i(q)]`. -/
def p1zfπ {X : P1zfPack} (h : P1zfAdm ρ X.E) (i : P1GIdx X.nN X.nT X.nC)
    (q : (p1g2Psi X.E i).O) : P1zfM ρ := p1zfCl ρ ⟨p1zfo X.E i q, h.cls i q⟩

/-- **The topology**: `U` is open if its preimage is open in every chart of every family with the
conditions `P1zfAdm ρ`. -/
instance p1zfTop (ρ : P1zfRho) : TopologicalSpace (P1zfM ρ) where
  IsOpen U := ∀ (X : P1zfPack) (h : P1zfAdm ρ X.E) i, IsOpen (p1zfπ h i ⁻¹' U)
  isOpen_univ _ _ _ := isOpen_univ
  isOpen_inter _ _ h h' X hX i := (h X hX i).inter (h' X hX i)
  isOpen_sUnion S H X hX i := by
    rw [sUnion_eq_biUnion, preimage_iUnion₂]
    exact isOpen_biUnion fun U hU => H U hU X hX i

lemma p1zf_isOpen_iff {U : Set (P1zfM ρ)} : IsOpen U ↔
    ∀ (X : P1zfPack) (h : P1zfAdm ρ X.E) i, IsOpen (p1zfπ h i ⁻¹' U) := Iff.rfl

/-! ## 3. The charts are open embeddings -/

section Chart

variable {X Y : P1zfPack} (hX : P1zfAdm ρ X.E) (hY : P1zfAdm ρ Y.E)

lemma p1zfπ_eq {i : P1GIdx X.nN X.nT X.nC} {i' : P1GIdx Y.nN Y.nT Y.nC}
    {q : (p1g2Psi X.E i).O} {q' : (p1g2Psi Y.E i').O} : p1zfπ hX i q = p1zfπ hY i' q' ↔
      Nonempty (StableMap.Iso (p1zfo X.E i q) (p1zfo Y.E i' q')) := p1zfCl_eq

theorem p1zfπ_injective (i : P1GIdx X.nN X.nT X.nC) : Injective (p1zfπ hX i) := fun q q' h => by
  obtain ⟨f⟩ := (p1zfπ_eq hX hX).1 h
  have := p1g2_hG X.E i
  exact t4g_eq_of_iso (Φ := p1g2Psi X.E i) f

theorem p1zfπ_continuous (i : P1GIdx X.nN X.nT X.nC) : Continuous (p1zfπ hX i) :=
  continuous_def.2 fun _ hU => hU X hX i

theorem p1zfπ_isOpenMap (i : P1GIdx X.nN X.nT X.nC) : IsOpenMap (p1zfπ hX i) := by
  intro W hW Y hY i'
  refine isOpen_iff_forall_mem_open.2 fun q' hq' => ?_
  obtain ⟨q, hq, e⟩ := hq'
  obtain ⟨V, τ, g, hV, hqV, rfl, hi, hd⟩ :=
    p1zf_cross hX.ok hY.ok hX.charts hY.charts i i' q q' ((p1zfπ_eq hX hY).1 e)
  have hd' := hd.restrict (hV.inter hW) inter_subset_left
  refine ⟨τ '' (V ∩ W), ?_, ?_, mem_image_of_mem τ ⟨hqV, hq⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx.2, (p1zfπ_eq hX hY).2 (hi x hx.1)⟩
  · rw [hd'.image_eq]
    exact hd'.isOpen_target

/-- **Every chart is an open embedding into the space of isomorphism classes.** -/
theorem p1zf_isOpenEmbedding_chart (i : P1GIdx X.nN X.nT X.nC) :
    Topology.IsOpenEmbedding (p1zfπ hX i) :=
  .of_continuous_injective_isOpenMap (p1zfπ_continuous hX i) (p1zfπ_injective hX i)
    (p1zfπ_isOpenMap hX i)

end Chart

/-- **A class which lies on no chart is an isolated point.** -/
theorem p1zf_isOpen_singleton {x : P1zfM ρ}
    (hx : ∀ (X : P1zfPack) (h : P1zfAdm ρ X.E) i, x ∉ range (p1zfπ h i)) : IsOpen {x} := by
  intro X h i
  have : p1zfπ h i ⁻¹' {x} = ∅ := by
    ext q
    exact ⟨fun hq => hx X h i ⟨q, hq⟩, fun hq => hq.elim⟩
  rw [this]
  exact isOpen_empty

/-! ## 4. The polyfolds `Z_X` -/

section Incl

variable {X Y : P1zfPack} (hX : P1zfAdm ρ X.E) (hY : P1zfAdm ρ Y.E)

/-- Every object of `Z_X` is in the image of a chart. -/
lemma p1zf_exists_pt (α : (p1g2Cat X.E).Obj) : ∃ i q, (p1g2Psi X.E i).obj q = α := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 α.2
  obtain ⟨q, hq⟩ := p1g2_hsurj X.E i ⟨α.1, hi⟩
  have hq' : ((p1g2Unif X.E i).obj q).1 = α.1 := by rw [hq]
  exact ⟨i, q, Subtype.ext hq'⟩

include hX in
lemma p1zf_ob_cls (α : (p1g2Cat X.E).Obj) :
    α.1.dom.arithGenus = 0 ∧ P1soClass α.1.dom α.1.u := by
  obtain ⟨i, q, rfl⟩ := p1zf_exists_pt α
  exact hX.cls i q

lemma p1zf_iso_iff {α β : (p1g2Cat X.E).Obj} :
    (p1g2Cat X.E).toGroupoidStr.Isomorphic α β ↔ Nonempty (StableMap.Iso α.1 β.1) := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    exact ⟨φ.1.2.2⟩
  · rintro ⟨f⟩
    exact ⟨⟨⟨_, _, f⟩, α.2, β.2⟩, rfl, rfl⟩

/-- **The map `|Z_X| → P1zfM ρ`**, `[α] ↦ [α]`. -/
def p1zfIncl : (p1g2Cat X.E).OrbitSpace → P1zfM ρ :=
  Quotient.lift (fun α : (p1g2Cat X.E).Obj => p1zfCl ρ ⟨α.1, p1zf_ob_cls hX α⟩)
    fun _ _ h => p1zfCl_eq.2 (p1zf_iso_iff.1 h)

lemma p1zfIncl_π (α : (p1g2Cat X.E).Obj) :
    p1zfIncl hX ((p1g2Cat X.E).π α) = p1zfCl ρ ⟨α.1, p1zf_ob_cls hX α⟩ := rfl

lemma p1zfIncl_chart (i : P1GIdx X.nN X.nT X.nC) (q : (p1g2Psi X.E i).O) :
    p1zfIncl hX ((p1g2Cat X.E).π ((p1g2Psi X.E i).obj q)) = p1zfπ hX i q := rfl

theorem p1zfIncl_injective : Injective (p1zfIncl hX) := by
  intro x y h
  obtain ⟨α, rfl⟩ := (p1g2Cat X.E).toGroupoidStr.surjective_π x
  obtain ⟨β, rfl⟩ := (p1g2Cat X.E).toGroupoidStr.surjective_π y
  exact (p1g2Cat X.E).π_eq_π_iff.2 (p1zf_iso_iff.2 (p1zfCl_eq.1 h))

/-- The point set of `Z_X` is the union of the charts of `X`. -/
theorem p1zfIncl_range : range (p1zfIncl hX) = ⋃ i, range (p1zfπ hX i) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨α, rfl⟩ := (p1g2Cat X.E).toGroupoidStr.surjective_π z
    obtain ⟨i, q, rfl⟩ := p1zf_exists_pt α
    exact mem_iUnion.2 ⟨i, q, rfl⟩
  · intro hx
    obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, p1zfIncl_chart hX i q⟩

/-- **The point set of `Z_X` is open.** -/
theorem p1zf_isOpen_range : IsOpen (range (p1zfIncl hX)) := by
  rw [p1zfIncl_range]
  exact isOpen_iUnion fun i => (p1zf_isOpenEmbedding_chart hX i).isOpen_range

/-- **`|Z_X| → P1zfM ρ` is an open embedding** for the natural topology of `Z_X` (from any
transition data): the point set of `Z_X` is open, and its natural topology is the induced one. -/
theorem p1zf_isOpenEmbedding_incl (T : (p1g2UC X.E).TransitionData) :
    @Topology.IsOpenEmbedding _ _ ((basicOf _ T).natTop (p1g2_hasClassUniformizers X.E)) _
      (p1zfIncl hX) := by
  let _ := (basicOf _ T).natTop (p1g2_hasClassUniformizers X.E)
  refine .of_continuous_injective_isOpenMap ?_ (p1zfIncl_injective hX) ?_
  · refine continuous_def.2 fun U hU z hz => ?_
    obtain ⟨α, rfl⟩ := (p1g2Cat X.E).toGroupoidStr.surjective_π z
    obtain ⟨i, q, rfl⟩ := p1zf_exists_pt α
    refine ⟨_, rfl, p1g2Psi X.E i, ⟨i, rfl, q, rfl⟩, q, rfl, p1zfπ hX i ⁻¹' U, hU X hX i, hz, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
  · intro W hW
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, rfl, Φ, ⟨i, rfl, -⟩, q, rfl, V, hV, hqV, hsub⟩ := hW z hz
    refine ⟨p1zfπ hX i '' V, ?_, p1zfπ_isOpenMap hX i V hV, q, hqV, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hsub ⟨x, hx, rfl⟩, p1zfIncl_chart hX i x⟩

/-- **The common part of two families** is open in the space of isomorphism classes. -/
theorem p1zf_isOpen_common : IsOpen (range (p1zfIncl hX) ∩ range (p1zfIncl hY)) :=
  (p1zf_isOpen_range hX).inter (p1zf_isOpen_range hY)

/-- The filter of neighbourhoods at a point of a chart. -/
theorem p1zf_nhds (i : P1GIdx X.nN X.nT X.nC) (q : (p1g2Psi X.E i).O) :
    𝓝 (p1zfπ hX i q) = map (p1zfπ hX i) (𝓝 q) :=
  ((p1zf_isOpenEmbedding_chart hX i).map_nhds_eq q).symm

/-- The identity between the classes for two systems of radius functions. -/
def p1zfIdM (ρ ρ' : P1zfRho) : P1zfM ρ → P1zfM ρ' := id

/-- **At the points of a family the topology does not depend on `ρ`.** -/
theorem p1zf_nhds_indep {ρ' : P1zfRho} (hX' : P1zfAdm ρ' X.E) {x : P1zfM ρ}
    (hx : x ∈ range (p1zfIncl hX)) : map (p1zfIdM ρ ρ') (𝓝 x) = 𝓝 (p1zfIdM ρ ρ' x) := by
  rw [p1zfIncl_range] at hx
  obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hx
  have e : p1zfIdM ρ ρ' (p1zfπ hX i q) = p1zfπ hX' i q := rfl
  rw [e, p1zf_nhds hX i q, p1zf_nhds hX' i q, Filter.map_map]
  rfl

end Incl

/-! ## 5. Examples: the classes without nodes -/

/-- The classes of the stable maps without nodes. -/
def p1zfSmooth (ρ : P1zfRho) : Set (P1zfM ρ) := {x | ∃ α, p1zfCl ρ α = x ∧ α.1.dom.nodes = ∅}

lemma p1zf_mem_smooth {X : P1zfPack} (hX : P1zfAdm ρ X.E) (i : P1GIdx X.nN X.nT X.nC)
    (q : (p1g2Psi X.E i).O) : p1zfπ hX i q ∈ p1zfSmooth ρ ↔ P1p12Gl X.E i q := by
  constructor
  · rintro ⟨α, h, hα⟩
    by_contra hq
    obtain ⟨f⟩ := p1zfCl_eq.1 h
    exact (p1pq_isEmpty_nodal X.E hq hα).false f.symm
  · exact fun hq => ⟨_, rfl, p1zf_nodes_gl X.E hq⟩

/-- The points without nodes form an open set in every chart. -/
lemma p1zf_isOpen_gl {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (i : P1GIdx nN nT nC) :
    IsOpen {q : (p1g2Psi D i).O | P1p12Gl D i q} := by
  cases i with
  | sm => exact isOpen_univ
  | N s j =>
    exact (p1ohThin_N isCutoff_stdCutoff D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      (D.rN s j)).isOpen
  | T j =>
    have h := (p1ohThin_T isCutoff_stdCutoff D.CT (D.hΛo j) (D.κT j) (D.rT j) (D.ρT j)).isOpen
    have : Subsingleton (Fin sphTree2.k) := inferInstanceAs (Subsingleton (Fin 1))
    have e : {q : (p1g2Psi D (.T j)).O | P1p12Gl D (.T j) q} =
        {q : (p1g2Psi D (.T j)).O | ∀ i, q.down.1.1.2 i ≠ 0} := by
      ext q
      refine ⟨fun hq i => ?_, fun hq => hq _⟩
      rw [Subsingleton.elim i p1nbJ]
      exact hq
    rw [e]
    exact h
  | C s j => exact (p1ohThin_C isCutoff_stdCutoff D.CC (D.rC s j)).isOpen

/-- **The classes without nodes form an open set.** -/
theorem p1zf_isOpen_smooth : IsOpen (p1zfSmooth ρ) := by
  intro X hX i
  have e : p1zfπ hX i ⁻¹' p1zfSmooth ρ = {q | P1p12Gl X.E i q} := by
    ext q; exact p1zf_mem_smooth hX i q
  rw [e]
  exact p1zf_isOpen_gl X.E i

/-- **Every class on a chart is a limit of classes without nodes.** -/
theorem p1zf_nodal_mem_closure {X : P1zfPack} (hX : P1zfAdm ρ X.E)
    (i : P1GIdx X.nN X.nT X.nC) (q : (p1g2Psi X.E i).O) :
    p1zfπ hX i q ∈ closure (p1zfSmooth ρ) := by
  refine closure_mono (s := p1zfπ hX i '' {q | P1p12Gl X.E i q}) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (p1zf_mem_smooth hX i x).2 hx
  · exact image_closure_subset_closure_image (p1zfπ_continuous hX i)
      ⟨q, p1pq_dense_gl X.E i q, rfl⟩

/-! ## 6. Families of small size -/

section Small

variable {X Y : P1zfPack} (hX : P1zfAdm ρ X.E) (hY : P1zfAdm ρ Y.E)

/-- The solutions of `∂̄_J u = 0`, as classes. -/
def p1zfSol (ρ : P1zfRho) : Set (P1zfM ρ) := {x | ∃ α, p1zfCl ρ α = x ∧ P1soSol α.1}

/-- **`Z_X` contains all solutions** in the sense of `p1ua_mem`. -/
def P1zfAll {nN nT nC : ℕ} (D : P1GData2 nN nT nC) : Prop :=
  ∀ α : StableMap omS2 3 3 D.d, P1soSol α → ∃ β : (p1g2Cat D).Obj, Nonempty (α.Iso β.1)

include hX in
/-- **The solutions lie in the point set of `Z_X`.** -/
theorem p1zf_sol_mem (h : P1zfAll X.E) : p1zfSol ρ ⊆ range (p1zfIncl hX) := by
  rintro _ ⟨α, rfl, hα⟩
  obtain ⟨β, hβ⟩ := h α.1 hα
  exact ⟨(p1g2Cat X.E).π β, (p1zfCl_eq.2 hβ).symm⟩

end Small

/-- The family `F` with the chosen tree charts put in is `F`. -/
theorem p1zfOf_E {σ : P1faSize} (F : P1FinFam) (hF : P1faFit σ F) : (p1zfOf F hF).E = F.D :=
  (p1zfOf F hF).E_eq

/-- **On families of small size the conditions hold and `Z` contains all solutions.** -/
theorem p1zf_small_adm {ρ : P1zfRho} (hρ : P1zfSys ρ) : ∃ σ : P1faSize, ∀ (F : P1FinFam)
    (hF : P1faFit σ F), P1zfAdm ρ (p1zfOf F hF).E ∧ P1zfAll (p1zfOf F hF).E := by
  obtain ⟨σ, h⟩ := hρ.and p1ua_small_mem
  refine ⟨σ, fun F hF => ⟨P1zfAdm.E (X := p1zfOf F hF) (h F hF).1, ?_⟩⟩
  rw [p1zfOf_E]
  exact (h F hF).2

/-- **The common neighbourhood of the solutions.**  For two families `X`, `Y` with the conditions
`P1zfAdm ρ` which contain all solutions, the point sets of `Z_X` and `Z_Y` are open in the space of
all isomorphism classes, and their common part is open and contains all solutions. -/
theorem p1zf_common_nhd {ρ : P1zfRho} {X Y : P1zfPack} (hX : P1zfAdm ρ X.E) (hY : P1zfAdm ρ Y.E)
    (sX : P1zfAll X.E) (sY : P1zfAll Y.E) :
    IsOpen (range (p1zfIncl hX)) ∧ IsOpen (range (p1zfIncl hY)) ∧
      p1zfSol ρ ⊆ range (p1zfIncl hX) ∩ range (p1zfIncl hY) :=
  ⟨p1zf_isOpen_range hX, p1zf_isOpen_range hY,
    subset_inter (p1zf_sol_mem hX sX) (p1zf_sol_mem hY sY)⟩

/-- **The point set of every `Z_F` of small size is a neighbourhood of the set of solutions.** -/
theorem p1zf_mem_nhdsSet {ρ : P1zfRho} {X : P1zfPack} (hX : P1zfAdm ρ X.E) (sX : P1zfAll X.E) :
    range (p1zfIncl hX) ∈ 𝓝ˢ (p1zfSol ρ) :=
  (p1zf_isOpen_range hX).mem_nhdsSet.2 (p1zf_sol_mem hX sX)

end GWMemoir
