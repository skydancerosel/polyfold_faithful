import GWMemoir.P1Hm4
import GWMemoir.P1Zf13
import GWMemoir.P1Hc3

/-!
# The space `Z` of all stable maps of genus zero with three marked points and class `[ℙ¹]`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6, 3.13, 3.22,
3.27 and Definition 3.26, for the full subcategory of **all** stable maps of the class `(3, δ₀)`, of
arithmetic genus `0`, with three marked points and of the class `[ℙ¹]`.

* `p1hmZCat`: this category; its isotropy groups are trivial (`p1hc_zf_aut`); `p1hmZEquiv`: its
  isomorphism classes are the points of `P1zfM ρ`;
* `p1hmToZ`: a uniformizer of a smaller full subcategory as one of `p1hmZCat`;
* `p1hmZ_cov_iff`: the covering condition for the charts `p1hmToZ`;
* `p1hm_exists_seq`: a family with any index type may be replaced by a sequence of its charts;
* **`p1hmZ_structure`**: for a family `Φ_i`, `i ∈ κ`, of charts on `p1hmZCat` with trivial groups
  and second countable domains, of which countably many cover, with the local transition property
  and the closure condition with one neighbourhood for all targets: Theorem 3.13, a metrizable,
  second countable, paracompact topology in which the charts are open embeddings, Theorem 3.22 and
  the polyfold structure for every transition data, and the existence of a locally finite
  shrinking;
* **`p1hmZ_shrunk`**: the shrunk family in the form of `t4gUC`, on the full subcategory of its
  objects, whose orbit space is homeomorphic to that of `p1hmZCat`;
* **`p1hmZ_emb`**, `p1hmZ_emb_X`: the polyfolds `Z_{X,Y}` and `Z_X` of `GWMemoir.P1Zf11` and
  `GWMemoir.P1Zf13` are open parts of `Z`, by maps which are sc-diffeomorphisms in the charts;
* **`p1hm_witness`**: the conditions on a family hold together for the charts of `Z_{X,Y}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The category of all stable maps -/

/-- **All stable maps** of arithmetic genus `0`, with three marked points and of class `[ℙ¹]`. -/
def p1hmZOb (_ : Unit) : Set (StableMap omS2 3 3 p1zfd) :=
  {α | α.dom.arithGenus = 0 ∧ P1soClass α.dom α.u}

lemma p1hmZ_mem {α : StableMap omS2 3 3 p1zfd} : α ∈ ⋃ i, p1hmZOb i ↔
    α.dom.arithGenus = 0 ∧ P1soClass α.dom α.u :=
  ⟨fun h => (mem_iUnion.1 h).choose_spec, fun h => mem_iUnion.2 ⟨(), h⟩⟩

/-- **The isotropy groups are trivial.** -/
theorem p1hmZ_haut : ∀ α ∈ ⋃ i, p1hmZOb i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α :=
  fun α hα g => p1hc_zf_aut ⟨α, p1hmZ_mem.1 hα⟩ g

/-- **The category of all stable maps** of genus `0` with three marked points and class `[ℙ¹]`. -/
abbrev p1hmZCat : GroupoidalCategory.{1} := t4gCat p1hmZOb p1hmZ_haut

/-- An object of `p1hmZCat`. -/
def p1hmZObj (α : P1zfMap) : p1hmZCat.Obj := ⟨α.1, p1hmZ_mem.2 α.2⟩

/-- **The isomorphism classes of `p1hmZCat` are the points of `P1zfM ρ`.** -/
def p1hmZEquiv (ρ : P1zfRho) : p1hmZCat.OrbitSpace ≃ P1zfM ρ where
  toFun := Quotient.lift (fun α : p1hmZCat.Obj => p1zfCl ρ ⟨α.1, p1hmZ_mem.1 α.2⟩)
    fun _ _ h => p1zfCl_eq.2 (p1hm_iso_iff.1 h)
  invFun := Quotient.lift (fun α : P1zfMap => p1hmZCat.π (p1hmZObj α))
    fun _ _ h => p1hm_π_iff.2 h
  left_inv x := by
    obtain ⟨α, rfl⟩ := p1hmZCat.toGroupoidStr.surjective_π x
    rfl
  right_inv x := by
    obtain ⟨α, rfl⟩ := p1zfCl_surj x
    rfl

lemma p1hmZEquiv_π (ρ : P1zfRho) (α : p1hmZCat.Obj) :
    p1hmZEquiv ρ (p1hmZCat.π α) = p1zfCl ρ ⟨α.1, p1hmZ_mem.1 α.2⟩ := rfl

section ToZ

variable {S : Set (StableMap omS2 3 3 p1zfd)}
  {hf : ∀ α ∈ S, ∀ β ∈ S, Finite (StableMap.Iso α β)}

/-- **A uniformizer of a full subcategory as one of `p1hmZCat`**, if its objects have genus `0` and
class `[ℙ¹]`. -/
def p1hmToZ (Ψ : (gwSub S hf).Uniformizer)
    (h : ∀ x, (Ψ.obj x).1.dom.arithGenus = 0 ∧ P1soClass (Ψ.obj x).1.dom (Ψ.obj x).1.u) :
    p1hmZCat.Uniformizer := p1hmCo Ψ fun x => p1hmZ_mem.2 (h x)

lemma p1hmToZ_obj (Ψ : (gwSub S hf).Uniformizer) (h) (x : Ψ.O) :
    ((p1hmToZ Ψ h).obj x).1 = (Ψ.obj x).1 := rfl

end ToZ

/-- **The covering condition**: every stable map of genus `0` and class `[ℙ¹]` is isomorphic to an
object of a chart. -/
theorem p1hmZ_cov_iff {κ : Type*} {Φ : κ → p1hmZCat.Uniformizer} : P1hmCov Φ ↔
    ∀ α : StableMap omS2 3 3 p1zfd, α.dom.arithGenus = 0 → P1soClass α.dom α.u →
      ∃ i x, Nonempty (α.Iso ((Φ i).obj x).1) :=
  ⟨fun h α hg hc => h ⟨α, p1hmZ_mem.2 ⟨hg, hc⟩⟩, fun h α =>
    h α.1 (p1hmZ_mem.1 α.2).1 (p1hmZ_mem.1 α.2).2⟩

/-- **Countably many charts suffice**, from a sequence of indices. -/
theorem p1hmZ_count {κ : Type*} {Φ : κ → p1hmZCat.Uniformizer} {e : ℕ → κ}
    (h : ∀ α : StableMap omS2 3 3 p1zfd, α.dom.arithGenus = 0 → P1soClass α.dom α.u →
      ∃ n x, Nonempty (α.Iso ((Φ (e n)).obj x).1)) : P1hmCount Φ :=
  p1hmCount_of_seq fun α => h α.1 (p1hmZ_mem.1 α.2).1 (p1hmZ_mem.1 α.2).2

/-! ## 2. The structure on `Z` -/

/-- **A family is replaced by a sequence of its charts**: if countably many charts of `Φ` cover,
there is `e : ℕ → κ` such that `Φ ∘ e` covers, has the local transition property and the closure
condition, and gives the same topology.  So the index type may lie in any universe. -/
theorem p1hm_exists_seq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ} {ι : Type} {Ob : ι → Set (StableMap om m k d)}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {κ : Type*} [Nonempty κ] {Φ : κ → (t4gCat Ob haut).Uniformizer} (hct : P1hmCount Φ)
    (hL : P1hmLoc Φ) (hcl : P1hmClosed Φ) : ∃ e : ℕ → κ, P1hmCount (Φ ∘ e) ∧ P1hmLoc (Φ ∘ e) ∧
      P1hmClosed (Φ ∘ e) ∧ p1hmTop (Φ ∘ e) = p1hmTop Φ := by
  obtain ⟨s, hs, hc⟩ := id hct
  obtain ⟨e, he⟩ : ∃ e : ℕ → κ, s ⊆ range e := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => Classical.arbitrary κ, empty_subset _⟩
    · obtain ⟨e, he⟩ := hs.exists_eq_range hne
      exact ⟨e, he.subset⟩
  have hcov : P1hmCov (Φ ∘ e) := fun α => by
    obtain ⟨i, hi, x, h⟩ := hc α
    obtain ⟨n, rfl⟩ := he hi
    exact ⟨n, x, h⟩
  refine ⟨e, hcov.count, fun i j => hL _ _, fun i o => ?_, p1hmTop_eq hcov hct.cov
    (fun i j => hL _ _) fun i j => hL _ _⟩
  obtain ⟨U, h1, h2, h3⟩ := hcl (e i) o
  exact ⟨U, h1, h2, fun j => h3 _⟩

section Main

variable {κ : Type*} {Φ : κ → p1hmZCat.Uniformizer} (hG : ∀ i, Subsingleton (Φ i).G)
  (hSC : ∀ i, SecondCountableTopology (Φ i).O) (hct : P1hmCount Φ) (hL : P1hmLoc Φ)
  (hcl : P1hmClosed Φ)

include hG hSC hct hL hcl

/-- **The structure on the space `Z` of all stable maps** of genus `0` with three marked points and
class `[ℙ¹]`, from a family of charts with any index type. -/
theorem p1hmZ_structure :
    Theorem_3_13 (p1hmUC Φ) (p1hmCS Φ) ∧
    (∀ i, @Topology.IsOpenEmbedding _ _ _ (p1hmTop Φ) (p1hmπ Φ i)) ∧
    @T3Space _ (p1hmTop Φ) ∧ @SecondCountableTopology _ (p1hmTop Φ) ∧
    @MetrizableSpace _ (p1hmTop Φ) ∧ @ParacompactSpace _ (p1hmTop Φ) ∧
    Nonempty (p1hmUC Φ).TransitionData ∧
    (∀ T : (p1hmUC Φ).TransitionData, (basicOf _ T).natTop (p1hmHB hct.cov) = p1hmTop Φ ∧
      Theorem_3_22 (p1hmUC Φ) T ∧ ∃ hm : @MetrizableSpace p1hmZCat.OrbitSpace
        ((basicOf _ T).natTop (p1hmHB hct.cov)),
      (basicOf _ T).IsZhou ∧ (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ T).toGCTOfMetrizable (p1hmHB hct.cov)
        hm).toGroupoidStr.OrbitSpace)) ∧
    Nonempty (P1hmShr Φ) :=
  ⟨p1hm_theorem_3_13 hG hL, p1hm_isOpenEmbedding hG hL, p1hm_t3 hG hL hct.cov hcl,
    p1hm_secondCountable hG hL hSC hct, p1hm_metrizable hG hL hSC hct hcl,
    p1hm_paracompact hG hL hSC hct hcl, ⟨p1hmTD hG hL⟩,
    fun T => ⟨p1hm_natTop hct.cov hL T _, p1hm_theorem_3_22 hG hL hSC hct hcl T,
      p1hm_polyfold hG hL hSC hct hcl T⟩,
    p1hm_exists_shr hG hL hct.cov (p1hm_metrizable hG hL hSC hct hcl)⟩

omit hG hSC hct hL hcl in
/-- **The shrunk family in the form of `t4gUC`**: on the full subcategory of its objects, every
object is an object of a chart, the family is point-finite and countable, and Theorems 3.13, 3.22
and the second countability hold; the inclusion of its orbit space into `Z` is a
homeomorphism. -/
theorem p1hmZ_shrunk {κ : Type} {Φ : κ → p1hmZCat.Uniformizer} (hG : ∀ i, Subsingleton (Φ i).G)
    (hSC : ∀ i, SecondCountableTopology (Φ i).O) (hct : P1hmCount Φ) (hL : P1hmLoc Φ)
    (hcl : P1hmClosed Φ) (S : P1hmShr Φ) : Countable S.Idx ∧
    (∀ i α, ∃ x, (p1hmEx (S.fam hG) i).obj x = α) ∧
    Theorem_3_13 (t4gUC _ (p1hmObR_haut (S.fam hG)) (p1hmObR_fin _) (p1hmEx _)) (t4gCS _ _ _ _) ∧
    PointFinite (t4gUC _ (p1hmObR_haut (S.fam hG)) (p1hmObR_fin _) (p1hmEx _)) ∧
    (∀ T, Theorem_3_22 (t4gUC _ (p1hmObR_haut (S.fam hG)) (p1hmObR_fin _) (p1hmEx _)) T) ∧
    (∀ T, Theorem_1_6_sc (t4gUC _ (p1hmObR_haut (S.fam hG)) (p1hmObR_fin _) (p1hmEx _)) T
      (p1hmEP_hB _)) ∧
    ∀ T, @IsHomeomorph _ _ ((basicOf (t4gUC _ (p1hmObR_haut (S.fam hG)) (p1hmObR_fin _)
        (p1hmEx _)) T).natTop (p1hmEP_hB _)) (p1hmTop Φ)
      (p1hmJ (p1hmObR_haut (S.fam hG)) p1hmZ_haut (p1hmObR_sub (S.fam hG))) := by
  have hc := S.count hG hL hSC hct
  refine ⟨S.countable hG (p1hm_secondCountable hG hL hSC hct), p1hmEP_hsurj _,
    p1hmEP_theorem_3_13 (S.hG' hG) (S.hL hG hL), p1hmEP_pointFinite (S.pf hG),
    p1hmEP_theorem_3_22 (S.hG' hG) (S.hL hG hL) (S.hSC hG hSC) hc (S.closed hG hL hct hcl),
    p1hmEP_sc (S.hG' hG) (S.hL hG hL) (S.hSC hG hSC) hc, fun T => ?_⟩
  have h := (p1hmEP_isHomeomorph (S.hL hG hL) (S.cov hG)).1
  rw [S.top_eq hG hL hct.cov] at h
  have e : (basicOf (t4gUC _ (p1hmObR_haut (S.fam hG)) (p1hmObR_fin _) (p1hmEx _)) T).natTop
      (p1hmEP_hB _) = p1hmTop (p1hmEP (S.fam hG)) :=
    p1hm_natTop (p1hmEP_cov _) (p1hmEP_hL (S.hL hG hL)) T _
  rw [e]
  exact h

end Main

/-! ## 3. The charts of `Z_{X,Y}` -/

section Small

variable {ρ : P1zfRho} {X Y : P1zfPack} (hX : P1zfAdm ρ X.E) (hY : P1zfAdm ρ Y.E)

theorem p1hmU_cov (X Y : P1zfPack) : P1hmCov (p1zfUPsi X Y) := fun α => by
  obtain ⟨i, q, rfl⟩ := p1zfU_exists_pt α
  exact ⟨i, q, ⟨StableMap.Iso.refl _⟩⟩

include hX hY

theorem p1hmU_loc : P1hmLoc (p1zfUPsi X Y) :=
  p1hmLoc_of_ne (p1zfU_hG X Y) (p1zfU_hL hX hY)

theorem p1hmU_closed : P1hmClosed (p1zfUPsi X Y) := p1hmClosed_of_finite fun i j o => by
  by_cases hij : i = j
  · subst hij
    exact ⟨univ, isOpen_univ, mem_univ _, t4g_closedAt_self⟩
  · exact p1zfU_closed hX hY i j hij o

/-- **The conditions on a family hold together** for the charts of `Z_{X,Y}`. -/
theorem p1hm_witness : (∀ i, Subsingleton (p1zfUPsi X Y i).G) ∧
    (∀ i, SecondCountableTopology (p1zfUPsi X Y i).O) ∧ P1hmCount (p1zfUPsi X Y) ∧
    P1hmLoc (p1zfUPsi X Y) ∧ P1hmClosed (p1zfUPsi X Y) ∧ P1hmPF (p1zfUPsi X Y) :=
  ⟨p1zfU_hG X Y, p1zfU_hSC X Y, (p1hmU_cov X Y).count, p1hmU_loc hX hY, p1hmU_closed hX hY,
    p1hmPF_of_finite⟩

/-- **The natural topology of `Z_{X,Y}`** is the topology of memoir Definition 3.26. -/
theorem p1hmU_top : p1zfUTop hX hY = p1hmTop (p1zfUPsi X Y) :=
  p1hm_natTop (p1hmU_cov X Y) (p1hmU_loc hX hY) _ _

theorem p1hmU_sub : ⋃ i, p1zfUOb X Y i ⊆ ⋃ i, p1hmZOb i := fun α hα =>
  p1hmZ_mem.2 (p1zfU_cls hX hY ⟨α, hα⟩)

variable {κ : Type*} {Φ : κ → p1hmZCat.Uniformizer}

/-- **`Z_{X,Y}` is an open part of `Z`**: for a covering family `Φ` on `p1hmZCat` whose charts are
compatible with the charts of `X` and `Y`, the map `[α] ↦ [α]` is an open embedding, and in the
charts it is given by sc-diffeomorphisms between open sets. -/
theorem p1hmZ_emb (hcov : P1hmCov Φ) (hc : ∀ i j, P1hmLocT (p1zfUPsi X Y i) (Φ j)) :
    @Topology.IsOpenEmbedding _ _ (p1zfUTop hX hY) (p1hmTop Φ)
      (p1hmJ (p1zfU_haut X Y) p1hmZ_haut (p1hmU_sub hX hY)) ∧
    ∀ i j (q : (p1zfUPsi X Y i).O) (q' : (Φ j).O),
      p1hmJ (p1zfU_haut X Y) p1hmZ_haut (p1hmU_sub hX hY) (p1hmπ (p1zfUPsi X Y) i q) =
        p1hmπ Φ j q' →
      ∃ (V : Set (p1zfUPsi X Y i).O) (τ : (p1zfUPsi X Y i).O → (Φ j).O)
        (g : (Φ j).O → (p1zfUPsi X Y i).O), IsOpen V ∧ q ∈ V ∧ τ q = q' ∧
        (p1zfUPsi X Y i).P.IsScDiffeoOn (Φ j).P τ g V (τ '' V) ∧
        ∀ x ∈ V, p1hmJ (p1zfU_haut X Y) p1hmZ_haut (p1hmU_sub hX hY)
          (p1hmπ (p1zfUPsi X Y) i x) = p1hmπ Φ j (τ x) := by
  refine ⟨?_, fun i j q q' h => p1hmJ_chart _ hc h⟩
  rw [p1hmU_top hX hY]
  exact p1hmJ_isOpenEmbedding _ (p1hmU_cov X Y) hcov hc

/-- The map of `p1hmZ_emb` is `p1zfUIncl` through `p1hmZEquiv`. -/
theorem p1hmZ_emb_incl (z) : p1hmZEquiv ρ
    (p1hmJ (p1zfU_haut X Y) p1hmZ_haut (p1hmU_sub hX hY) z) = p1zfUIncl hX hY z := by
  obtain ⟨α, rfl⟩ := (p1zfUcat X Y).toGroupoidStr.surjective_π z
  rfl

omit hY in
/-- **`Z_X` is an open part of `Z`.** -/
theorem p1hmZ_emb_X (hcov : P1hmCov Φ) (hc : ∀ i j, P1hmLocT (p1zfUPsi X X i) (Φ j))
    (T : (p1g2UC X.E).TransitionData) : @Topology.IsOpenEmbedding _ _
      ((basicOf _ T).natTop (p1g2_hasClassUniformizers X.E)) (p1hmTop Φ)
      (p1hmJ (p1zfU_haut X X) p1hmZ_haut (p1hmU_sub hX hX) ∘ p1zfUL X X) := by
  let _ := (basicOf _ T).natTop (p1g2_hasClassUniformizers X.E)
  let _ := p1zfUTop hX hX
  let _ := p1hmTop Φ
  exact (p1hmZ_emb hX hX hcov hc).1.comp (p1zfUL_isOpenEmbedding hX hX T)

end Small

end GWMemoir
