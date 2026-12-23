import GWMemoir.P1Zf12

/-!
# The polyfold on the charts of two families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6, 3.13, 3.22: the
polyfold `Z` does not depend on the covering family of charts near the solutions.

For two families `X`, `Y` with the conditions `P1zfAdm ρ` let `Z_{X,Y}` be the full subcategory of
stable maps on the images of the charts of both (`p1zfUcat X Y`), with all these charts.

* `p1zfU_hL`, `p1zfU_theorem_3_13`, `p1zfUTD`: Theorem 3.13 and the transition data;
* **`p1zfU_theorem_3_22`**: Theorem 3.22; **`p1zfU_polyfold`**: `Z_{X,Y}` is a polyfold (a
  metrizable natural topology, (ZHOU), effective, with a polyfold class);
* `p1zfUIncl`, `p1zfUIncl_isOpenEmbedding`: `|Z_{X,Y}| → P1zfM ρ` is an open embedding;
* `p1zfUL`, `p1zfUR`, **`p1zfUL_isOpenEmbedding`**, **`p1zfUR_isOpenEmbedding`**: the inclusions
  of `|Z_X|` and `|Z_Y|` into `|Z_{X,Y}|` are open embeddings;
* **`p1zfM_t2`**: the space of all isomorphism classes `P1zfM ρ` is a Hausdorff space.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Union

variable {ρ : P1zfRho} {X Y : P1zfPack} (hX : P1zfAdm ρ X.E) (hY : P1zfAdm ρ Y.E)

/-! ## 1. Theorems 3.13 and 3.22 -/

include hX hY in
/-- **The local transition property for all pairs of charts of `X` and `Y`.** -/
theorem p1zfU_hL : ∀ i j, i ≠ j →
    T4gLocalTrans (p1zfUOb X Y) (p1zfU_haut X Y) (p1zfUPsi X Y i) (p1zfUPsi X Y j) := by
  rintro (i | i) (j | j) - <;> refine (p1zf_localTrans_iff _ _).2 ?_
  · exact p1zf_cross hX.ok hX.ok hX.charts hX.charts i j
  · exact p1zf_cross hX.ok hY.ok hX.charts hY.charts i j
  · exact p1zf_cross hY.ok hX.ok hY.charts hX.charts i j
  · exact p1zf_cross hY.ok hY.ok hY.charts hY.charts i j

/-- The uniformizer construction on `Z_{X,Y}`. -/
abbrev p1zfUUC (X Y : P1zfPack) : (p1zfUcat X Y).UniformizerConstruction :=
  t4gUC _ _ (p1zfUOb_fin X Y) (p1zfUUnif X Y)

include hX hY in
/-- **Memoir Theorem 3.13 for `Z_{X,Y}`.** -/
theorem p1zfU_theorem_3_13 : Theorem_3_13 (p1zfUUC X Y) (t4gCS _ _ _ _) :=
  t4g_theorem_3_13 (p1zfU_hG X Y) (p1zfU_hL hX hY)

/-- **The transition data of `Z_{X,Y}`.** -/
abbrev p1zfUTD : (p1zfUUC X Y).TransitionData :=
  gwTransitionData (p1zfU_theorem_3_13 hX hY) t4g_csClosed t4g_pointFinite

/-- **Memoir Proposition 3.10 for `Z_{X,Y}`.** -/
theorem p1zfU_hB (X Y : P1zfPack) : (p1zfUUC X Y).HasClassUniformizers := t4gHB (p1zfU_hsurj X Y)

include hX hY in
theorem p1zfU_closed : ∀ i j, i ≠ j → ∀ o : (p1zfUPsi X Y i).O,
    ∃ U : Set (p1zfUPsi X Y i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1zfUPsi X Y i) (p1zfUPsi X Y j) U := by
  rintro (i | i) (j | j) - o
  · exact p1zf_closed hX hX i j o
  · exact p1zf_closed hX hY i j o
  · exact p1zf_closed hY hX i j o
  · exact p1zf_closed hY hY i j o

include hX hY in
/-- **Memoir Theorem 3.22 for `Z_{X,Y}`**, for every transition data. -/
theorem p1zfU_theorem_3_22 (T : (p1zfUUC X Y).TransitionData) : Theorem_3_22 (p1zfUUC X Y) T :=
  t4g_theorem_3_22_of_closed (p1zfU_hG X Y) (p1zfU_hL hX hY) (p1zfU_closed hX hY) T

/-- The natural topology of `Z_{X,Y}`. -/
abbrev p1zfUTop : TopologicalSpace (p1zfUcat X Y).OrbitSpace :=
  (basicOf _ (p1zfUTD hX hY)).natTop (p1zfU_hB X Y)

/-- **`|Z_{X,Y}|` is metrizable.** -/
theorem p1zfU_metrizable : @MetrizableSpace _ (p1zfUTop hX hY) :=
  (t4g_theorem_3_22_iff (p1zfU_hsurj X Y) (p1zfU_hSC X Y) (p1zfUTD hX hY)).1.1
    (p1zfU_theorem_3_22 hX hY _)

/-- **`Z_{X,Y}` is a polyfold** (memoir Theorem 1.6): the natural topology is metrizable, the
construction has the property (ZHOU) and is effective, and there is a polyfold class. -/
theorem p1zfU_polyfold : ∃ hm : @MetrizableSpace (p1zfUcat X Y).OrbitSpace (p1zfUTop hX hY),
    (basicOf _ (p1zfUTD hX hY)).IsZhou ∧
    (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
    (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
    Nonempty (PolyfoldClass ((basicOf _ (p1zfUTD hX hY)).toGCTOfMetrizable (p1zfU_hB X Y)
      hm).toGroupoidStr.OrbitSpace) :=
  t4g_polyfold_structure (p1zfU_hsurj X Y) (p1zfU_hSC X Y) (p1zfU_hG X Y) (p1zfU_hL hX hY)
    (p1zfU_theorem_3_22 hX hY _)

/-! ## 2. The inclusions -/

/-- The chart `i` of `Z_{X,Y}` in the space of isomorphism classes. -/
def p1zfUπ : ∀ i, (p1zfUPsi X Y i).O → P1zfM ρ
  | .inl i => p1zfπ hX i
  | .inr i => p1zfπ hY i

lemma p1zfU_exists_pt (α : (p1zfUcat X Y).Obj) : ∃ i q, (p1zfUPsi X Y i).obj q = α := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 α.2
  obtain ⟨q, hq⟩ := p1zfU_hsurj X Y i ⟨α.1, hi⟩
  have hq' : ((p1zfUUnif X Y i).obj q).1 = α.1 := by rw [hq]
  exact ⟨i, q, Subtype.ext hq'⟩

include hX hY in
lemma p1zfU_cls (α : (p1zfUcat X Y).Obj) :
    α.1.dom.arithGenus = 0 ∧ P1soClass α.1.dom α.1.u := by
  obtain ⟨i | i, q, rfl⟩ := p1zfU_exists_pt α
  · exact hX.cls i q
  · exact hY.cls i q

lemma p1zfU_iso_iff {α β : (p1zfUcat X Y).Obj} :
    (p1zfUcat X Y).toGroupoidStr.Isomorphic α β ↔ Nonempty (StableMap.Iso α.1 β.1) := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    exact ⟨φ.1.2.2⟩
  · rintro ⟨f⟩
    exact ⟨⟨⟨_, _, f⟩, α.2, β.2⟩, rfl, rfl⟩

/-- **The map `|Z_{X,Y}| → P1zfM ρ`**, `[α] ↦ [α]`. -/
def p1zfUIncl : (p1zfUcat X Y).OrbitSpace → P1zfM ρ :=
  Quotient.lift (fun α : (p1zfUcat X Y).Obj => p1zfCl ρ ⟨α.1, p1zfU_cls hX hY α⟩)
    fun _ _ h => p1zfCl_eq.2 (p1zfU_iso_iff.1 h)

lemma p1zfUIncl_chart (i) (q : (p1zfUPsi X Y i).O) :
    p1zfUIncl hX hY ((p1zfUcat X Y).π ((p1zfUPsi X Y i).obj q)) = p1zfUπ hX hY i q := by
  cases i <;> rfl

theorem p1zfUIncl_injective : Injective (p1zfUIncl hX hY) := by
  intro x y h
  obtain ⟨α, rfl⟩ := (p1zfUcat X Y).toGroupoidStr.surjective_π x
  obtain ⟨β, rfl⟩ := (p1zfUcat X Y).toGroupoidStr.surjective_π y
  exact (p1zfUcat X Y).π_eq_π_iff.2 (p1zfU_iso_iff.2 (p1zfCl_eq.1 h))

lemma p1zfUπ_continuous : ∀ i, Continuous (p1zfUπ (X := X) (Y := Y) hX hY i)
  | .inl i => p1zfπ_continuous hX i
  | .inr i => p1zfπ_continuous hY i

lemma p1zfUπ_isOpenMap : ∀ i, IsOpenMap (p1zfUπ (X := X) (Y := Y) hX hY i)
  | .inl i => p1zfπ_isOpenMap hX i
  | .inr i => p1zfπ_isOpenMap hY i

/-- **`|Z_{X,Y}| → P1zfM ρ` is an open embedding** for the natural topology. -/
theorem p1zfUIncl_isOpenEmbedding :
    @Topology.IsOpenEmbedding _ _ (p1zfUTop hX hY) _ (p1zfUIncl hX hY) := by
  let _ := p1zfUTop hX hY
  refine .of_continuous_injective_isOpenMap ?_ (p1zfUIncl_injective hX hY) ?_
  · refine continuous_def.2 fun U hU z hz => ?_
    obtain ⟨α, rfl⟩ := (p1zfUcat X Y).toGroupoidStr.surjective_π z
    obtain ⟨i, q, rfl⟩ := p1zfU_exists_pt α
    refine ⟨_, rfl, p1zfUPsi X Y i, ⟨i, rfl, q, rfl⟩, q, rfl, p1zfUπ hX hY i ⁻¹' U,
      hU.preimage (p1zfUπ_continuous hX hY i), ?_, ?_⟩
    · change p1zfUπ hX hY i q ∈ U
      rw [← p1zfUIncl_chart]
      exact hz
    · rintro _ ⟨x, hx, rfl⟩
      change p1zfUIncl hX hY _ ∈ U
      rw [p1zfUIncl_chart]
      exact hx
  · intro W hW
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, rfl, Φ, ⟨i, rfl, -⟩, q, rfl, V, hV, hqV, hsub⟩ := hW z hz
    refine ⟨p1zfUπ hX hY i '' V, ?_, p1zfUπ_isOpenMap hX hY i V hV, q, hqV,
      (p1zfUIncl_chart hX hY i q).symm⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hsub ⟨x, hx, rfl⟩, p1zfUIncl_chart hX hY i x⟩

/-- **The point set of `Z_{X,Y}`** is the union of those of `Z_X` and `Z_Y`. -/
theorem p1zfUIncl_range :
    range (p1zfUIncl hX hY) = range (p1zfIncl hX) ∪ range (p1zfIncl hY) := by
  rw [p1zfIncl_range, p1zfIncl_range]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨α, rfl⟩ := (p1zfUcat X Y).toGroupoidStr.surjective_π z
    obtain ⟨i | i, q, rfl⟩ := p1zfU_exists_pt α
    · exact Or.inl (mem_iUnion.2 ⟨i, q, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨i, q, rfl⟩)
  · rintro (h | h)
    · obtain ⟨i, q, rfl⟩ := mem_iUnion.1 h
      exact ⟨_, p1zfUIncl_chart hX hY (.inl i) q⟩
    · obtain ⟨i, q, rfl⟩ := mem_iUnion.1 h
      exact ⟨_, p1zfUIncl_chart hX hY (.inr i) q⟩

lemma p1zf_ob_subL : ⋃ i, p1g2Ob X.E i ⊆ ⋃ i, p1zfUOb X Y i :=
  iUnion_subset fun i => subset_iUnion (p1zfUOb X Y) (.inl i)

lemma p1zf_ob_subR : ⋃ i, p1g2Ob Y.E i ⊆ ⋃ i, p1zfUOb X Y i :=
  iUnion_subset fun i => subset_iUnion (p1zfUOb X Y) (.inr i)

variable (X Y) in
/-- **The inclusion functor `Z_X → Z_{X,Y}`.** -/
def p1zfULF : GroupoidFunctor (p1g2Cat X.E).toGroupoidStr (p1zfUcat X Y).toGroupoidStr :=
  t4gIncl p1zf_ob_subL

variable (X Y) in
/-- **The inclusion functor `Z_Y → Z_{X,Y}`.** -/
def p1zfURF : GroupoidFunctor (p1g2Cat Y.E).toGroupoidStr (p1zfUcat X Y).toGroupoidStr :=
  t4gIncl p1zf_ob_subR

variable (X Y) in
/-- The inclusion `|Z_X| → |Z_{X,Y}|`. -/
def p1zfUL : (p1g2Cat X.E).OrbitSpace → (p1zfUcat X Y).OrbitSpace := (p1zfULF X Y).orbitMap

variable (X Y) in
/-- The inclusion `|Z_Y| → |Z_{X,Y}|`. -/
def p1zfUR : (p1g2Cat Y.E).OrbitSpace → (p1zfUcat X Y).OrbitSpace := (p1zfURF X Y).orbitMap

lemma p1zfUL_comp : p1zfUIncl hX hY ∘ p1zfUL X Y = p1zfIncl hX := by
  funext z
  obtain ⟨α, rfl⟩ := (p1g2Cat X.E).toGroupoidStr.surjective_π z
  rfl

lemma p1zfUR_comp : p1zfUIncl hX hY ∘ p1zfUR X Y = p1zfIncl hY := by
  funext z
  obtain ⟨α, rfl⟩ := (p1g2Cat Y.E).toGroupoidStr.surjective_π z
  rfl

/-- **`|Z_X| → |Z_{X,Y}|` is an open embedding** for the natural topologies. -/
theorem p1zfUL_isOpenEmbedding (T : (p1g2UC X.E).TransitionData) :
    @Topology.IsOpenEmbedding _ _ ((basicOf _ T).natTop (p1g2_hasClassUniformizers X.E))
      (p1zfUTop hX hY) (p1zfUL X Y) := by
  let _ := (basicOf _ T).natTop (p1g2_hasClassUniformizers X.E)
  let _ := p1zfUTop hX hY
  refine Topology.IsOpenEmbedding.of_comp (p1zfUL X Y) (p1zfUIncl_isOpenEmbedding hX hY) ?_
  rw [p1zfUL_comp]
  exact p1zf_isOpenEmbedding_incl hX T

/-- **`|Z_Y| → |Z_{X,Y}|` is an open embedding** for the natural topologies. -/
theorem p1zfUR_isOpenEmbedding (T : (p1g2UC Y.E).TransitionData) :
    @Topology.IsOpenEmbedding _ _ ((basicOf _ T).natTop (p1g2_hasClassUniformizers Y.E))
      (p1zfUTop hX hY) (p1zfUR X Y) := by
  let _ := (basicOf _ T).natTop (p1g2_hasClassUniformizers Y.E)
  let _ := p1zfUTop hX hY
  refine Topology.IsOpenEmbedding.of_comp (p1zfUR X Y) (p1zfUIncl_isOpenEmbedding hX hY) ?_
  rw [p1zfUR_comp]
  exact p1zf_isOpenEmbedding_incl hY T

end Union

/-! ## 3. The space of all isomorphism classes is Hausdorff -/

/-- **`P1zfM ρ` is a Hausdorff space.** -/
instance p1zfM_t2 (ρ : P1zfRho) : T2Space (P1zfM ρ) := by
  classical
  -- a class off all charts is separated from every other class
  have key : ∀ x y : P1zfM ρ, x ≠ y →
      (∀ (X : P1zfPack) (h : P1zfAdm ρ X.E) i, x ∉ range (p1zfπ h i)) →
      ∃ u v : Set (P1zfM ρ), IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v := by
    intro x y hxy hx
    refine ⟨{x}, {x}ᶜ, p1zf_isOpen_singleton hx, ?_, rfl, hxy.symm, disjoint_compl_right⟩
    intro X h i
    have : p1zfπ h i ⁻¹' {x}ᶜ = univ :=
      eq_univ_of_forall fun q hq => hx X h i ⟨q, hq⟩
    rw [this]
    exact isOpen_univ
  refine ⟨fun x y hxy => ?_⟩
  by_cases hx : ∀ (X : P1zfPack) (h : P1zfAdm ρ X.E) i, x ∉ range (p1zfπ h i)
  · exact key x y hxy hx
  by_cases hy : ∀ (X : P1zfPack) (h : P1zfAdm ρ X.E) i, y ∉ range (p1zfπ h i)
  · obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := key y x hxy.symm hy
    exact ⟨v, u, hv, hu, h2, h1, h3.symm⟩
  push Not at hx hy
  obtain ⟨X, hX, i, q, rfl⟩ := hx
  obtain ⟨Y, hY, i', q', rfl⟩ := hy
  let _ := p1zfUTop hX hY
  have := p1zfU_metrizable hX hY
  have he := p1zfUIncl_isOpenEmbedding hX hY
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := t2_separation
    (x := (p1zfUcat X Y).π ((p1zfUPsi X Y (.inl i)).obj q))
    (y := (p1zfUcat X Y).π ((p1zfUPsi X Y (.inr i')).obj q')) fun e =>
      hxy (congrArg (p1zfUIncl hX hY) e)
  exact ⟨_, _, he.isOpenMap u hu, he.isOpenMap v hv, ⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩,
    disjoint_image_of_injective he.injective h3⟩

end GWMemoir
