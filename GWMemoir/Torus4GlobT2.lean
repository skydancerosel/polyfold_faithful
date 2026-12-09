import GWMemoir.Torus4GlobT1
import GWMemoir.Torus4GlobObj

/-!
# The transitions of `Z_{0,4}(T^{2n})` through the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (p. 30),
§3.3 (Theorem 3.13, Lemmas 3.14–3.17, pp. 70–73), Theorem 1.6, for the family of
`GWMemoir.Torus4Glob`: the smooth chart `Ψ_sm` and the nodal charts `Ψ_{s, j}` of the splittings
`12 | 34`, `13 | 24`, `14 | 23` (`s = 0, 1, 2`) at the points `q_j`.

**Where the charts overlap.**  An object of a nodal chart over `a = 0` has a node; the objects of
the smooth chart and those of the nodal charts over `a ≠ 0` have none, and an isomorphism of noded
Riemann surfaces maps nodal pairs to nodal pairs (`t4g_iso_nodes_empty`).  Two objects over
`a = 0` of different splittings are not isomorphic: an isomorphism of `S² ⊔ S²` maps the two
marked points of one sphere to marked points on one sphere (`t4g_side_iff`,
`t4g_not_iso_zero_zero`).  So

* the transitions between a nodal chart and the smooth chart live over `a ≠ 0`
  (`t4g_ne_zero_of_iso_sm`);
* the transitions between nodal charts of different splittings live over `a ≠ 0` and `a' ≠ 0`
  (`t4g_ne_zero_of_iso_nn`), where both are compared with the smooth chart;
* only two nodal charts of the same splitting meet over `a = 0`.

**Reduction.**  With a chart map of every nodal chart into the smooth chart over `a ≠ 0`
(`T4gNodeChart`, the analytic statement of Lemma 3.17 with Theorem 2.55 and its corollary on the
region `a ≠ 0`; for `12 | 34` it is `T4gNodeSmSc`, `t4g_nodeChart_zero`) and the local
transition property of two nodal charts of the same splitting at the points over `a = 0`
(`T4gSameZero`), the local transition property holds for every pair of distinct charts
(**`t4g_hL_of_charts`**), and the polyfold structure on `Z` follows from Theorem 3.22
(**`memoir_polyfold_structure_torus4_glob_charts`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Nodes and components -/

section Surf

/-- **An isomorphism of noded Riemann surfaces maps nodal pairs onto nodal pairs**: if the source
has no node, neither has the target. -/
theorem t4g_iso_nodes_empty {m : ℕ} {X Y : NodalSurface m} (F : X.Iso Y) (h : X.nodes = ∅) :
    Y.nodes = ∅ := by
  rw [← F.nodes, h, image_empty]

/-- A continuous self-map of `S² ⊔ S²` maps two points of one sphere to points of one sphere. -/
theorem t4g_sum_side {f : S22 → S22} (hf : Continuous f) {u v : S22}
    (huv : (u ∈ range (Sum.inl : S2 → S22) ∧ v ∈ range (Sum.inl : S2 → S22)) ∨
      (u ∈ range (Sum.inr : S2 → S22) ∧ v ∈ range (Sum.inr : S2 → S22))) :
    f u ∈ range (Sum.inl : S2 → S22) ↔ f v ∈ range (Sum.inl : S2 → S22) := by
  have key : ∀ (ι : S2 → S22), Continuous ι → ∀ x y : S2,
      (f (ι x) ∈ range (Sum.inl : S2 → S22) → f (ι y) ∈ range (Sum.inl : S2 → S22)) := by
    intro ι hι x y hx
    have hc : IsPreconnected (range (f ∘ ι)) :=
      isPreconnected_range (hf.comp hι)
    have hsub := hc.subset_isClopen isClopen_range_inl ⟨f (ι x), ⟨x, rfl⟩, hx⟩
    exact hsub ⟨y, rfl⟩
  rcases huv with ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ | ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  · exact ⟨key _ continuous_inl x y, key _ continuous_inl y x⟩
  · exact ⟨key _ continuous_inr x y, key _ continuous_inr y x⟩

/-- The second marked point on the first sphere: `z₂` for `12 | 34`, `z₃` for `13 | 24`, `z₄`
for `14 | 23`. -/
def t4gPair : Fin 3 → Fin 4 := ![1, 2, 3]

lemma t4gSigma_pair_iff : ∀ s s' : Fin 3, ((t4gSigma s' (t4gPair s) : Fin 4) : ℕ) < 2 ↔ s = s' := by
  decide

lemma t4gSigma_zero_val (s : Fin 3) : t4gSigma s 0 = 0 := by
  fin_cases s <;> decide

/-- **On the nodal domain of the splitting `s'`, the marked point `t4gPair s` lies on the sphere
of `z₁` iff `s = s'`.** -/
theorem t4g_side_iff (s s' : Fin 3) :
    (twoSpheres.relabelMarked (t4gSigma s')).marked (t4gPair s) ∈ range (Sum.inl : S2 → S22) ↔
      s = s' :=
  (torus4Node_marked_component (t4gSigma s' (t4gPair s))).trans (t4gSigma_pair_iff s s')

lemma t4g_marked_zero_inl (s : Fin 3) :
    (twoSpheres.relabelMarked (t4gSigma s)).marked 0 ∈ range (Sum.inl : S2 → S22) := by
  change twoSpheres.marked (t4gSigma s 0) ∈ _
  rw [t4gSigma_zero_val]
  exact ⟨pt 0, rfl⟩

/-- **Two nodal domains of different splittings are not isomorphic.** -/
theorem t4g_not_iso_zero_zero {s s' : Fin 3} (hss : s ≠ s')
    (F : (twoSpheres.relabelMarked (t4gSigma s)).Iso (twoSpheres.relabelMarked (t4gSigma s'))) :
    False := by
  have hf : Continuous (F.φ : S22 → S22) := F.φ.continuous
  have h := t4g_sum_side hf (Or.inl ⟨t4g_marked_zero_inl s, (t4g_side_iff s s).2 rfl⟩)
  have e0 : (F.φ : S22 → S22) ((twoSpheres.relabelMarked (t4gSigma s)).marked 0) =
      (twoSpheres.relabelMarked (t4gSigma s')).marked 0 := F.marked 0
  have e1 : (F.φ : S22 → S22) ((twoSpheres.relabelMarked (t4gSigma s)).marked (t4gPair s)) =
      (twoSpheres.relabelMarked (t4gSigma s')).marked (t4gPair s) := F.marked _
  rw [e0, e1] at h
  exact hss ((t4g_side_iff s s').1 (h.1 (t4g_marked_zero_inl s')))

end Surf

/-! ## 2. The objects of the family -/

section Obj

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

/-- The nodal chart of the splitting `s` at `q_j`. -/
abbrev t4gPN (s : Fin 3) (j : Fin N) : (t4gZCat L hsq hskew As δs h0s hmonos c).Uniformizer :=
  t4gZPsi L hsq hskew As δs h0s hmonos c (some (s, j))

/-- The smooth chart. -/
abbrev t4gPS : (t4gZCat L hsq hskew As δs h0s hmonos c).Uniformizer :=
  t4gZPsi L hsq hskew As δs h0s hmonos c none

local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos c
local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos c

/-- The region `a ≠ 0` of the nodal chart `(s, j)`. -/
def t4gVs (s : Fin 3) (j : Fin N) : Set (PN s j).O := {p | p.down.1.1 ≠ 0}

lemma isOpen_t4gVs (s : Fin 3) (j : Fin N) :
    IsOpen (t4gVs L hsq hskew As δs h0s hmonos c s j) := by
  have hc : Continuous fun p : (PN s j).O => p.down.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)
  exact isOpen_ne.preimage hc

variable {L hsq hskew As δs h0s hmonos c}

/-- The domain of the object at `p` of the nodal chart `(s, j)`. -/
lemma t4g_obj_dom (s : Fin 3) (j : Fin N) (p : (PN s j).O) :
    ((PN s j).obj p).1.dom = (nodeGoodDom (saQBallPt p.down)).relabelMarked (t4gSigma s) :=
  t4nObj_dom (om := torusOmega L J₀ hsq hskew) (σ := t4gSigma s) p.down

/-- Over `a = 0` the domain is the nodal domain of the splitting. -/
lemma t4g_obj_dom_zero {s : Fin 3} {j : Fin N} {p : (PN s j).O} (h : p.down.1.1 = 0) :
    ((PN s j).obj p).1.dom = twoSpheres.relabelMarked (t4gSigma s) := by
  rw [t4g_obj_dom, nodeGoodDom_zero (a := saQBallPt p.down) h]

/-- Over `a ≠ 0` the domain has no node. -/
lemma t4g_obj_nodes_ne {s : Fin 3} {j : Fin N} {p : (PN s j).O} (h : p.down.1.1 ≠ 0) :
    ((PN s j).obj p).1.dom.nodes = ∅ := by
  rw [t4g_obj_dom, nodeGoodDom_ne (a := saQBallPt p.down) h]
  rfl

/-- Over `a = 0` the domain has a node. -/
lemma t4g_obj_nodes_zero {s : Fin 3} {j : Fin N} {p : (PN s j).O} (h : p.down.1.1 = 0) :
    ((PN s j).obj p).1.dom.nodes ≠ ∅ := by
  rw [t4g_obj_dom_zero h]
  exact ne_of_mem_of_not_mem' (mem_singleton s(Sum.inl (pt 2), Sum.inr (pt 2)))
    (Set.notMem_empty _)

/-- The objects of the smooth chart have no node. -/
lemma t4g_sm_nodes (z : (PS).O) : ((PS).obj z).1.dom.nodes = ∅ := by
  obtain ⟨κ, x, rfl⟩ := t4g_torus4O_mk z
  rfl

/-- **An object of a nodal chart isomorphic to an object of the smooth chart is over
`a ≠ 0`.** -/
theorem t4g_ne_zero_of_iso_sm {s : Fin 3} {j : Fin N} {p : (PN s j).O} {z : (PS).O}
    (f : StableMap.Iso ((PN s j).obj p).1 ((PS).obj z).1) : p.down.1.1 ≠ 0 := by
  intro h
  exact t4g_obj_nodes_zero h (t4g_iso_nodes_empty f.symm.φ (t4g_sm_nodes z))

/-- **Isomorphic objects of nodal charts of different splittings are over `a ≠ 0` and
`a' ≠ 0`.** -/
theorem t4g_ne_zero_of_iso_nn {s s' : Fin 3} (hss : s ≠ s') {j j' : Fin N} {p : (PN s j).O}
    {p' : (PN s' j').O} (f : StableMap.Iso ((PN s j).obj p).1 ((PN s' j').obj p').1) :
    p.down.1.1 ≠ 0 ∧ p'.down.1.1 ≠ 0 := by
  by_cases h : p.down.1.1 = 0
  · exfalso
    by_cases h' : p'.down.1.1 = 0
    · have key : ∀ X Y : NodalSurface 4, X = twoSpheres.relabelMarked (t4gSigma s) →
          Y = twoSpheres.relabelMarked (t4gSigma s') → X.Iso Y → False := by
        rintro _ _ rfl rfl F
        exact t4g_not_iso_zero_zero hss F
      exact key _ _ (t4g_obj_dom_zero h) (t4g_obj_dom_zero h') f.φ
    · exact t4g_obj_nodes_zero h (t4g_iso_nodes_empty f.symm.φ (t4g_obj_nodes_ne h'))
  · refine ⟨h, fun h' => ?_⟩
    exact t4g_obj_nodes_zero h' (t4g_iso_nodes_empty f.φ (t4g_obj_nodes_ne h))

end Obj

/-! ## 3. Chart maps into the smooth chart and the local transition property -/

section Trans

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos c
local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos c

/-- **A chart map of the nodal chart `(s, j)` into the smooth chart over `a ≠ 0`**: an
sc-diffeomorphism `τ` of `{a ≠ 0} ⊆ O_{q_j}` onto an open subset of `Λ₀ × E₀ / Λ'` with
`Ψ_{s, j}(p) ≅ Ψ_sm(τ p)`, every point of `O_{q_j}` whose object is isomorphic to an object of
the smooth chart being over `a ≠ 0` (memoir Lemma 3.17 on the region `a ≠ 0`, with Theorem 2.55
and its corollary). -/
def T4gNodeChart (s : Fin 3) (j : Fin N) : Prop :=
  ∃ (τ : (PN s j).O → (PS).O) (g : (PS).O → (PN s j).O),
    T4gChartTo (PN s j) (PS) (t4gVs L hsq hskew As δs h0s hmonos c s j) τ g

/-- **Two nodal charts of the same splitting over `a = 0`**: the local transition property of
`(Ψ_{s, j}, Ψ_{s, j'})` at the elements whose source is over `a = 0`. -/
def T4gSameZero (s : Fin 3) (j j' : Fin N) : Prop :=
  T4gLocalTransOn _ _ (PN s j) (PN s j') {p | p.down.1.1 = 0}

variable {L hsq hskew As δs h0s hmonos c}

instance t4gPS_subsingleton : Subsingleton (PS).G :=
  t4g_hG L hsq hskew As δs h0s hmonos c none

instance t4gPN_subsingleton (s : Fin 3) (j : Fin N) : Subsingleton (PN s j).G :=
  t4g_hG L hsq hskew As δs h0s hmonos c (some (s, j))

/-- **The chart map of `12 | 34` from `T4gNodeSmSc`** (`t4gTau`, `λ(a) = κ(c(a))`). -/
theorem t4g_nodeChart_zero {j : Fin N} (H : T4gNodeSmSc L hsq As δs h0s hmonos c j) :
    T4gNodeChart L hsq hskew As δs h0s hmonos c 0 j := by
  obtain ⟨ξ, g, hξ, hd⟩ := H
  refine ⟨t4gTau L hsq As δs h0s hmonos c j ξ, g, hd, fun q hq => ?_, fun q z f => ?_⟩
  · have e := t4g_obj_tau (hskew := hskew) hξ q hq
    exact ⟨by rw [← e]; exact StableMap.Iso.refl _⟩
  · obtain ⟨f⟩ := f
    exact t4g_ne_zero_of_iso_sm f

/-- **The local transition property of every pair of distinct charts**, from the chart maps of
the nodal charts into the smooth chart over `a ≠ 0` and the transitions between nodal charts of
the same splitting over `a = 0`. -/
theorem t4g_hL_of_charts (H : ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos c s j)
    (HS : ∀ s j j', j ≠ j' → T4gSameZero L hsq hskew As δs h0s hmonos c s j j') :
    ∀ i i', i ≠ i' → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
      (t4gZPsi L hsq hskew As δs h0s hmonos c i') := by
  intro i i' hii
  rcases i with _ | ⟨s, j⟩ <;> rcases i' with _ | ⟨s', j'⟩
  · exact absurd rfl hii
  · obtain ⟨τ, g, Hc⟩ := H s' j'
    exact Hc.localTrans_inv
  · obtain ⟨τ, g, Hc⟩ := H s j
    exact Hc.localTrans
  · obtain ⟨τ, g, Hc⟩ := H s j
    obtain ⟨τ', g', Hc'⟩ := H s' j'
    refine t4g_localTrans_of_on (Hc.localTransOn_comp Hc') ?_
    by_cases hss : s = s'
    · subst hss
      have hjj : j ≠ j' := fun e => hii (by rw [e])
      intro h hs
      have hz : h.src.down.1.1 = 0 := not_not.1 hs
      exact HS s j j' hjj h hz
    · refine t4g_localTransOn_of_empty fun h hs => hs ?_
      obtain ⟨f⟩ := t4g_iso_of_trans h
      exact (t4g_ne_zero_of_iso_nn hss f).1

/-- The chart maps of all three splittings from `T4gNodeSmSc` for `12 | 34` and the chart maps of
`13 | 24` and `14 | 23`. -/
theorem t4g_nodeChart_all (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos c j)
    (H12 : ∀ s j, s ≠ 0 → T4gNodeChart L hsq hskew As δs h0s hmonos c s j) :
    ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos c s j := fun s j => by
  by_cases hs : s = 0
  · subst hs
    exact t4g_nodeChart_zero (H0 j)
  · exact H12 s j hs

/-- **The polyfold structure on `Z_{0,4}(T^{2n})` from the chart maps into the smooth chart**
(memoir Theorem 1.6 through `memoir_polyfold_structure`): given the chart maps of the nodal
charts into the smooth chart over `a ≠ 0`, the transitions between nodal charts of the same
splitting over `a = 0`, and Theorem 3.22 for the resulting transition data, `Z` is metrizable,
with (ZHOU), effective, with its polyfold class. -/
theorem memoir_polyfold_structure_torus4_glob_charts
    (H : ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos c s j)
    (HS : ∀ s j j', j ≠ j' → T4gSameZero L hsq hskew As δs h0s hmonos c s j j')
    (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c)
      (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
        (t4g_hL_of_charts H HS)) t4g_csClosed t4g_pointFinite)) :
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos c).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
          (t4g_hL_of_charts H HS)) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
        (t4g_hL_of_charts H HS)) t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c) (t4g_hL_of_charts H HS))
          t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
            hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure_torus4_glob L hsq hskew As δs h0s hmonos c
    (t4g_hL_of_charts H HS) h322

end Trans

end GWMemoir
