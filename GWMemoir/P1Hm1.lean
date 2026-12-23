import GWMemoir.P1GlobT3Gen

/-!
# The topology of the orbit space of a family of charts with any index type

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.26 and
Theorem 3.27, read against the 2021 book, Definition 19.2.1 and Theorem 19.2.2.

`Z = |𝒞|` for a full subcategory `𝒞 = t4gCat Ob haut` of stable maps with trivial isotropy, and
`Φ_i`, `i ∈ κ`, a family of uniformizers of `𝒞` with trivial groups.  The index type is arbitrary.

* `P1hmCov`, `P1hmLoc`, `P1hmClosed`, `P1hmCount`: every object is isomorphic to an object of some
  chart; the local transition property of all pairs; every point of every chart has **one**
  neighbourhood with the closure condition for all targets; countably many charts suffice;
* `p1hmπ`, `p1hmTop`: the charts `q ↦ [Φ_i(q)]` and the topology of memoir Definition 3.26: `W` is
  open iff its preimage in every chart is open;
* **`p1hm_isOpenEmbedding`**: the charts are open embeddings;
* **`p1hm_regular`**, `p1hm_t3`, **`p1hm_secondCountable`**, **`p1hm_metrizable`**,
  `p1hm_paracompact`: Theorem 3.27;
* **`p1hm_closed_iff_regular`**: the closure condition with one neighbourhood is the regularity
  of `Z`;
* **`p1hm_shrink`**: a locally finite shrinking of the charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. Spaces covered by open charts -/

section Space

variable {κ M : Type*} [TopologicalSpace M] {O : κ → Type*} [∀ i, TopologicalSpace (O i)]

/-- **Regularity of a space covered by open charts**, if every point of every chart has one
neighbourhood whose closure meets each chart only in points of the first chart. -/
theorem p1hm_regularSpace [∀ i, RegularSpace (O i)] (π : ∀ i, O i → M)
    (ho : ∀ i, Topology.IsOpenEmbedding (π i)) (hs : ∀ z, ∃ i x, π i x = z)
    (hc : ∀ i (o : O i), ∃ U : Set (O i), IsOpen U ∧ o ∈ U ∧
      ∀ j (q : O j), π j q ∈ closure (π i '' U) → π j q ∈ range (π i)) : RegularSpace M := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun z W hW => ?_
  obtain ⟨i, o, rfl⟩ := hs z
  obtain ⟨U, hU, hoU, h⟩ := hc i o
  have h1 : U ∩ π i ⁻¹' W ∈ 𝓝 o :=
    inter_mem (hU.mem_nhds hoU) ((ho i).continuous.continuousAt hW)
  obtain ⟨C, hC, hCc, hCs⟩ := exists_mem_nhds_isClosed_subset h1
  refine ⟨π i '' C, (ho i).isOpenMap.image_mem_nhds hC, ?_, ?_⟩
  · refine isClosed_of_closure_subset fun w hw => ?_
    obtain ⟨j, q, rfl⟩ := hs w
    obtain ⟨p, hp⟩ := h j q (closure_mono (image_mono fun x hx => (hCs hx).1) hw)
    rw [← hp] at hw ⊢
    refine ⟨p, ?_, rfl⟩
    have : p ∈ closure C := by
      rw [(ho i).isInducing.closure_eq_preimage_closure_image]; exact hw
    rwa [hCc.closure_eq] at this
  · rintro _ ⟨x, hx, rfl⟩; exact (hCs hx).2

/-- A space covered by open charts which are `T₀` is `T₀`. -/
theorem p1hm_t0Space [∀ i, T0Space (O i)] (π : ∀ i, O i → M)
    (ho : ∀ i, Topology.IsOpenEmbedding (π i)) (hs : ∀ z, ∃ i x, π i x = z) : T0Space M := by
  refine ⟨fun x y h => ?_⟩
  obtain ⟨i, p, rfl⟩ := hs x
  have hy : y ∈ range (π i) := (h.mem_open_iff (ho i).isOpen_range).1 ⟨p, rfl⟩
  obtain ⟨q, rfl⟩ := hy
  exact congrArg (π i) ((ho i).isInducing.inseparable_iff.1 h).eq

/-- **Second countability from countably many charts** which cover. -/
theorem p1hm_secondCountableSpace [∀ i, SecondCountableTopology (O i)] (π : ∀ i, O i → M)
    (ho : ∀ i, Topology.IsOpenEmbedding (π i)) {s : Set κ} (hsc : s.Countable)
    (hs : ∀ z, ∃ i ∈ s, ∃ x, π i x = z) : SecondCountableTopology M := by
  have := hsc.to_subtype
  have : ∀ i : s, SecondCountableTopology ↥(range (π i)) := fun i =>
    (ho i).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  exact secondCountableTopology_of_countable_cover (fun i : s => (ho i).isOpen_range)
    (eq_univ_of_forall fun z => by
      obtain ⟨i, hi, x, h⟩ := hs z; exact mem_iUnion.2 ⟨⟨i, hi⟩, x, h⟩)

/-- **A locally finite shrinking of the charts**, with the same index set. -/
theorem p1hm_shrinkSpace [T2Space M] [ParacompactSpace M] (π : ∀ i, O i → M)
    (ho : ∀ i, Topology.IsOpenEmbedding (π i)) (hs : ∀ z, ∃ i x, π i x = z) :
    ∃ V : ∀ i, Set (O i), (∀ i, IsOpen (V i)) ∧ (∀ z, ∃ i, ∃ x ∈ V i, π i x = z) ∧
      LocallyFinite fun i => π i '' V i := by
  obtain ⟨v, hv, hc, hf, hsub⟩ := precise_refinement (fun i => range (π i))
    (fun i => (ho i).isOpen_range) (eq_univ_of_forall fun z => by
      obtain ⟨i, x, h⟩ := hs z; exact mem_iUnion.2 ⟨i, x, h⟩)
  refine ⟨fun i => π i ⁻¹' v i, fun i => (hv i).preimage (ho i).continuous, fun z => ?_,
    hf.subset fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ z : z ∈ ⋃ i, v i)
    obtain ⟨x, rfl⟩ := hsub i hi
    exact ⟨i, x, hi, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hx

end Space

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}

variable {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-! ## 2. The conditions on a family -/

section Fam

variable {κ : Type*} (Φ : κ → (t4gCat Ob haut).Uniformizer)

/-- **Every object is isomorphic to an object of some chart.** -/
def P1hmCov : Prop :=
  ∀ α : (t4gCat Ob haut).Obj, ∃ i x, Nonempty (StableMap.Iso α.1 ((Φ i).obj x).1)

/-- **Countably many charts suffice.** -/
def P1hmCount : Prop :=
  ∃ s : Set κ, s.Countable ∧
    ∀ α : (t4gCat Ob haut).Obj, ∃ i ∈ s, ∃ x, Nonempty (StableMap.Iso α.1 ((Φ i).obj x).1)

/-- **The local transition property for all pairs of charts.** -/
def P1hmLoc : Prop := ∀ i j, T4gLocalTrans Ob haut (Φ i) (Φ j)

/-- **The closure condition with one neighbourhood for all targets.** -/
def P1hmClosed : Prop :=
  ∀ i (o : (Φ i).O), ∃ U : Set (Φ i).O, IsOpen U ∧ o ∈ U ∧ ∀ j, T4gClosedAt (Φ i) (Φ j) U

variable {Φ}

theorem P1hmCount.cov (h : P1hmCount Φ) : P1hmCov Φ := fun α =>
  let ⟨_, _, hs⟩ := h
  let ⟨i, _, x, f⟩ := hs α
  ⟨i, x, f⟩

/-- Countably many charts from a sequence of indices. -/
theorem p1hmCount_of_seq {e : ℕ → κ} (h : ∀ α : (t4gCat Ob haut).Obj, ∃ n x,
    Nonempty (StableMap.Iso α.1 ((Φ (e n)).obj x).1)) : P1hmCount Φ :=
  ⟨range e, countable_range e, fun α => let ⟨n, x, f⟩ := h α; ⟨e n, ⟨n, rfl⟩, x, f⟩⟩

/-- For a countable index type covering is enough. -/
theorem P1hmCov.count [Countable κ] (h : P1hmCov Φ) : P1hmCount Φ :=
  ⟨univ, countable_univ, fun α => let ⟨i, x, f⟩ := h α; ⟨i, mem_univ i, x, f⟩⟩

/-- For a finite index type the closure condition may be asked for pair by pair. -/
theorem p1hmClosed_of_finite [Finite κ] (h : ∀ i j (o : (Φ i).O), ∃ U : Set (Φ i).O,
    IsOpen U ∧ o ∈ U ∧ T4gClosedAt (Φ i) (Φ j) U) : P1hmClosed Φ := fun i o => by
  choose U hU hoU hc using fun j => h i j o
  exact ⟨⋂ j, U j, isOpen_iInter_of_finite hU, mem_iInter.2 hoU, fun j =>
    (hc j).mono (iInter_subset _ j)⟩

/-- The local transition property from the pairs `i ≠ j`. -/
theorem p1hmLoc_of_ne (hG : ∀ i, Subsingleton (Φ i).G)
    (h : ∀ i j, i ≠ j → T4gLocalTrans Ob haut (Φ i) (Φ j)) : P1hmLoc Φ := fun i j => by
  by_cases hij : i = j
  · subst hij
    have := hG i
    exact t4g_localTrans_self (Φ i)
  · exact h i j hij

/-! ## 3. The charts and the topology -/

/-- Two objects are isomorphic in `𝒞` iff the stable maps are isomorphic. -/
lemma p1hm_iso_iff {α β : (t4gCat Ob haut).Obj} :
    (t4gCat Ob haut).toGroupoidStr.Isomorphic α β ↔ Nonempty (StableMap.Iso α.1 β.1) := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    exact ⟨φ.1.2.2⟩
  · rintro ⟨f⟩
    exact ⟨⟨⟨_, _, f⟩, α.2, β.2⟩, rfl, rfl⟩

lemma p1hm_π_iff {α β : (t4gCat Ob haut).Obj} :
    (t4gCat Ob haut).π α = (t4gCat Ob haut).π β ↔ Nonempty (StableMap.Iso α.1 β.1) :=
  (t4gCat Ob haut).π_eq_π_iff.trans p1hm_iso_iff

variable (Φ) in
/-- **The chart** `q ↦ [Φ_i(q)]` of `Z`. -/
def p1hmπ (i : κ) (q : (Φ i).O) : (t4gCat Ob haut).OrbitSpace := (t4gCat Ob haut).π ((Φ i).obj q)

lemma p1hmπ_eq {i j : κ} {q : (Φ i).O} {q' : (Φ j).O} : p1hmπ Φ i q = p1hmπ Φ j q' ↔
    Nonempty (StableMap.Iso ((Φ i).obj q).1 ((Φ j).obj q').1) := p1hm_π_iff

lemma P1hmCov.surj (h : P1hmCov Φ) (z : (t4gCat Ob haut).OrbitSpace) :
    ∃ i x, p1hmπ Φ i x = z := by
  obtain ⟨α, rfl⟩ := (t4gCat Ob haut).toGroupoidStr.surjective_π z
  obtain ⟨i, x, ⟨f⟩⟩ := h α
  exact ⟨i, x, p1hm_π_iff.2 ⟨f.symm⟩⟩

variable (Φ) in
/-- **The topology of `Z`** (memoir Definition 3.26): `W` is open iff its preimage in every chart
is open. -/
@[instance_reducible] def p1hmTop : TopologicalSpace (t4gCat Ob haut).OrbitSpace :=
  ⨆ i, TopologicalSpace.coinduced (p1hmπ Φ i) inferInstance

theorem p1hm_isOpen_iff {W : Set (t4gCat Ob haut).OrbitSpace} :
    IsOpen[p1hmTop Φ] W ↔ ∀ i, IsOpen (p1hmπ Φ i ⁻¹' W) := by
  unfold p1hmTop
  rw [isOpen_iSup_iff]
  rfl

theorem p1hmπ_injective (hG : ∀ i, Subsingleton (Φ i).G) (i : κ) : Injective (p1hmπ Φ i) :=
  fun q q' h => by
    obtain ⟨f⟩ := p1hmπ_eq.1 h
    have := hG i
    exact t4g_eq_of_iso (Φ := Φ i) f

theorem p1hmπ_continuous (i : κ) : Continuous[_, p1hmTop Φ] (p1hmπ Φ i) := by
  let _ := p1hmTop Φ
  exact continuous_def.2 fun W hW => p1hm_isOpen_iff.1 hW i

theorem p1hmπ_isOpenMap (hL : P1hmLoc Φ) (i : κ) :
    @IsOpenMap _ _ _ (p1hmTop Φ) (p1hmπ Φ i) := by
  let _ := p1hmTop Φ
  intro W hW
  refine p1hm_isOpen_iff.2 fun j => isOpen_iff_forall_mem_open.2 fun q' hq' => ?_
  obtain ⟨q, hq, e⟩ := hq'
  obtain ⟨f⟩ := p1hmπ_eq.1 e
  obtain ⟨V, τ, g, hV, hqV, hτ, hi, hd⟩ := hL i j (t4gTr q q' f)
  change q ∈ V at hqV
  change τ q = q' at hτ
  have hd' := hd.restrict (hV.inter hW) inter_subset_left
  refine ⟨τ '' (V ∩ W), ?_, ?_, hτ ▸ mem_image_of_mem τ ⟨hqV, hq⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx.2, p1hmπ_eq.2 (hi x hx.1)⟩
  · rw [hd'.image_eq]
    exact hd'.isOpen_target

/-- **Every chart is an open embedding into `Z`.** -/
theorem p1hm_isOpenEmbedding (hG : ∀ i, Subsingleton (Φ i).G) (hL : P1hmLoc Φ) (i : κ) :
    @Topology.IsOpenEmbedding _ _ _ (p1hmTop Φ) (p1hmπ Φ i) := by
  let _ := p1hmTop Φ
  exact .of_continuous_injective_isOpenMap (p1hmπ_continuous i) (p1hmπ_injective hG i)
    (p1hmπ_isOpenMap hL i)

/-- If `Φ` covers and `Φ'` is compatible with it, an open set of `Φ` is open for `Φ'`. -/
theorem p1hmTop_le {κ' : Type*} {Φ' : κ' → (t4gCat Ob haut).Uniformizer} (hc : P1hmCov Φ)
    (hL : ∀ i j, T4gLocalTrans Ob haut (Φ' i) (Φ j)) : p1hmTop Φ' ≤ p1hmTop Φ := by
  intro W hW
  refine p1hm_isOpen_iff.2 fun j => isOpen_iff_forall_mem_open.2 fun q hq => ?_
  obtain ⟨i, x, ⟨f⟩⟩ := hc ((Φ' j).obj q)
  obtain ⟨V, τ, g, hV, hqV, hτ, hi, hd⟩ := hL j i (t4gTr q x f)
  change q ∈ V at hqV
  have ho := hd.isScSmoothOn.continuousOn.isOpen_inter_preimage hV (p1hm_isOpen_iff.1 hW i)
  have e : ∀ x ∈ V, p1hmπ Φ' j x = p1hmπ Φ i (τ x) := fun x hx => p1hm_π_iff.2 (hi x hx)
  refine ⟨_, fun x hx => ?_, ho, hqV, ?_⟩
  · change p1hmπ Φ' j x ∈ W
    rw [e x hx.1]
    exact hx.2
  · change p1hmπ Φ i (τ q) ∈ W
    rw [← e q hqV]
    exact hq

/-- **Two compatible covering families give the same topology.** -/
theorem p1hmTop_eq {κ' : Type*} {Φ' : κ' → (t4gCat Ob haut).Uniformizer} (hc : P1hmCov Φ)
    (hc' : P1hmCov Φ') (hL : ∀ i j, T4gLocalTrans Ob haut (Φ i) (Φ' j))
    (hL' : ∀ i j, T4gLocalTrans Ob haut (Φ' i) (Φ j)) : p1hmTop Φ = p1hmTop Φ' :=
  le_antisymm (p1hmTop_le hc' hL) (p1hmTop_le hc hL')

/-! ## 4. Theorem 3.27 -/

/-- The closure condition in `Z`: a point of a chart in the closure of `[Φ_i(U)]` lies in the
chart `i`. -/
theorem p1hm_mem_range_of_closure (hL : P1hmLoc Φ) (hG : ∀ i, Subsingleton (Φ i).G) {i j : κ}
    {U : Set (Φ i).O} (h : T4gClosedAt (Φ i) (Φ j) U) (q : (Φ j).O)
    (hq : p1hmπ Φ j q ∈ @closure _ (p1hmTop Φ) (p1hmπ Φ i '' U)) : p1hmπ Φ j q ∈ range (p1hmπ Φ i) := by
  let _ := p1hmTop Φ
  by_contra hne
  have h1 := h q (notMem_empty q) fun p => ⟨fun f => hne ⟨p, p1hmπ_eq.2 ⟨f⟩⟩⟩
  have h2 := (p1hm_isOpenEmbedding hG hL j).isOpenMap.image_mem_nhds h1
  obtain ⟨_, ⟨q', hq', rfl⟩, p, hp, e⟩ := mem_closure_iff_nhds.1 hq _ h2
  obtain ⟨f⟩ := p1hmπ_eq.1 e
  exact (hq' p hp).false f

section Main

variable (hG : ∀ i, Subsingleton (Φ i).G) (hL : P1hmLoc Φ) (hcov : P1hmCov Φ)

include hG hL hcov

/-- **`Z` is regular.** -/
theorem p1hm_regular (hcl : P1hmClosed Φ) : @RegularSpace _ (p1hmTop Φ) := by
  let _ := p1hmTop Φ
  have : ∀ i, RegularSpace (Φ i).O := fun i => by
    have := (Φ i).P.metrizableSpace
    infer_instance
  refine p1hm_regularSpace (p1hmπ Φ) (p1hm_isOpenEmbedding hG hL) hcov.surj fun i o => ?_
  obtain ⟨U, hU, hoU, h⟩ := hcl i o
  exact ⟨U, hU, hoU, fun j q hq => p1hm_mem_range_of_closure hL hG (h j) q hq⟩

/-- **`Z` is a regular Hausdorff space.** -/
theorem p1hm_t3 (hcl : P1hmClosed Φ) : @T3Space _ (p1hmTop Φ) := by
  let _ := p1hmTop Φ
  have := p1hm_regular hG hL hcov hcl
  have := p1hm_t0Space (p1hmπ Φ) (p1hm_isOpenEmbedding hG hL) hcov.surj
  infer_instance

/-- **The closure condition with one neighbourhood for all targets is the regularity of `Z`.** -/
theorem p1hm_closed_iff_regular : P1hmClosed Φ ↔ @RegularSpace _ (p1hmTop Φ) := by
  let _ := p1hmTop Φ
  refine ⟨p1hm_regular hG hL hcov, fun hr i o => ?_⟩
  have he := p1hm_isOpenEmbedding hG hL
  obtain ⟨C, hC, hCc, hCs⟩ :=
    exists_mem_nhds_isClosed_subset ((he i).isOpen_range.mem_nhds ⟨o, rfl⟩)
  refine ⟨p1hmπ Φ i ⁻¹' interior C, isOpen_interior.preimage (he i).continuous,
    mem_interior_iff_mem_nhds.2 hC, fun j q _ hq => ?_⟩
  have hq' : p1hmπ Φ j q ∈ Cᶜ := fun h => by
    obtain ⟨p, hp⟩ := hCs h
    obtain ⟨f⟩ := p1hmπ_eq.1 hp
    exact (hq p).false f
  filter_upwards [(he j).continuous.continuousAt.preimage_mem_nhds
    (hCc.isOpen_compl.mem_nhds hq')] with q' h' p hp
  refine ⟨fun f => h' ?_⟩
  rw [← p1hmπ_eq.2 ⟨f⟩]
  exact interior_subset hp

omit hcov in
/-- **`Z` is second countable** if countably many charts suffice. -/
theorem p1hm_secondCountable (hSC : ∀ i, SecondCountableTopology (Φ i).O) (hct : P1hmCount Φ) :
    @SecondCountableTopology _ (p1hmTop Φ) := by
  let _ := p1hmTop Φ
  obtain ⟨s, hs, h⟩ := hct
  refine p1hm_secondCountableSpace (p1hmπ Φ) (p1hm_isOpenEmbedding hG hL) hs fun z => ?_
  obtain ⟨α, rfl⟩ := (t4gCat Ob haut).toGroupoidStr.surjective_π z
  obtain ⟨i, hi, x, ⟨f⟩⟩ := h α
  exact ⟨i, hi, x, p1hm_π_iff.2 ⟨f.symm⟩⟩

omit hcov in
/-- **`Z` is metrizable.** -/
theorem p1hm_metrizable (hSC : ∀ i, SecondCountableTopology (Φ i).O) (hct : P1hmCount Φ)
    (hcl : P1hmClosed Φ) : @MetrizableSpace _ (p1hmTop Φ) := by
  let _ := p1hmTop Φ
  have := p1hm_t3 hG hL hct.cov hcl
  have := p1hm_secondCountable hG hL hSC hct
  exact metrizableSpace_of_t3_secondCountable _

omit hcov in
/-- **`Z` is paracompact.** -/
theorem p1hm_paracompact (hSC : ∀ i, SecondCountableTopology (Φ i).O) (hct : P1hmCount Φ)
    (hcl : P1hmClosed Φ) : @ParacompactSpace _ (p1hmTop Φ) := by
  let _ := p1hmTop Φ
  have := p1hm_metrizable hG hL hSC hct hcl
  let _ := metrizableSpaceMetric (t4gCat Ob haut).OrbitSpace
  infer_instance

/-- **A locally finite shrinking of the charts.** -/
theorem p1hm_shrink (hm : @MetrizableSpace _ (p1hmTop Φ)) :
    ∃ V : ∀ i, Set (Φ i).O, (∀ i, IsOpen (V i)) ∧ (∀ z, ∃ i, ∃ x ∈ V i, p1hmπ Φ i x = z) ∧
      @LocallyFinite _ _ (p1hmTop Φ) fun i => p1hmπ Φ i '' V i := by
  let _ := p1hmTop Φ
  let _ := metrizableSpaceMetric (t4gCat Ob haut).OrbitSpace
  exact p1hm_shrinkSpace (p1hmπ Φ) (p1hm_isOpenEmbedding hG hL) hcov.surj

end Main

end Fam

end GWMemoir
