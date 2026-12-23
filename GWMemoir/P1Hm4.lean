import GWMemoir.P1Hm3

/-!
# Families on two categories of stable maps: open embeddings, and the category of the images

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.6 and
Definition 3.26.

`𝒞 = t4gCat Ob haut`, `𝒞' = t4gCat Ob' haut'` are full subcategories of stable maps with trivial
isotropy and `⋃ Ob ⊆ ⋃ Ob'`; `Φ`, `Φ'` are families of uniformizers of `𝒞` and of `𝒞'`.

* `p1hmJ : |𝒞| → |𝒞'|`, `[α] ↦ [α]`; `p1hmJ_injective`, `p1hmJ_surjective`;
* **`p1hmJ_isOpenEmbedding`**: if all charts of `Φ` are compatible with all charts of `Φ'`, it is
  an open embedding for the topologies of memoir Definition 3.26;
* **`p1hmJ_chart`**: in the charts it is given by sc-diffeomorphisms between open sets;
* **`p1hmJ_natTop`**: the same for the natural topologies of any transition data;
* `p1hmCo`: a uniformizer as a uniformizer of a full subcategory which contains its objects;
* `p1hmObR Φ`, `p1hmEx Φ`, **`p1hmEP Φ`**: the full subcategory on the objects of the charts of
  `Φ`, on which every object is an object of a chart, and `Φ` as a family on it, in the form asked
  for by `t4gUC`; `p1hmEP_hsurj`, `p1hmEP_obj`, `p1hmEP_hL`, `p1hmEP_closed`, `p1hmEP_count`,
  `p1hmEP_pf`: the properties of `Φ` pass to it;
* **`p1hmEP_isHomeomorph`**: `|p1hmEP Φ| → |𝒞|` is a homeomorphism if `Φ` covers;
* **`p1hmEP_polyfold`**: the polyfold structure in the form of `t4gUC`, for a point-finite `Φ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}

/-! ## 1. The embedding -/

section Emb

variable {ι ι' : Type} {Ob : ι → Set (StableMap om m k d)} {Ob' : ι' → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hs : ⋃ i, Ob i ⊆ ⋃ i, Ob' i)

variable (haut haut') in
/-- **The map `|𝒞| → |𝒞'|`**, `[α] ↦ [α]`, of the inclusion functor. -/
def p1hmJ : (t4gCat Ob haut).OrbitSpace → (t4gCat Ob' haut').OrbitSpace :=
  GroupoidFunctor.orbitMap (G := (t4gCat Ob haut).toGroupoidStr)
    (H := (t4gCat Ob' haut').toGroupoidStr) (t4gIncl hs)

lemma p1hmJ_π (α : (t4gCat Ob haut).Obj) :
    p1hmJ haut haut' hs ((t4gCat Ob haut).π α) = (t4gCat Ob' haut').π ⟨α.1, hs α.2⟩ := rfl

theorem p1hmJ_injective : Injective (p1hmJ haut haut' hs) := by
  intro x y h
  obtain ⟨α, rfl⟩ := (t4gCat Ob haut).toGroupoidStr.surjective_π x
  obtain ⟨β, rfl⟩ := (t4gCat Ob haut).toGroupoidStr.surjective_π y
  have h' : (t4gCat Ob' haut').π ⟨α.1, hs α.2⟩ = (t4gCat Ob' haut').π ⟨β.1, hs β.2⟩ := h
  obtain ⟨f⟩ := p1hm_π_iff.1 h'
  exact p1hm_π_iff.2 ⟨f⟩

/-- The image of `|𝒞| → |𝒞'|`. -/
theorem p1hmJ_mem_range {α : (t4gCat Ob' haut').Obj} : (t4gCat Ob' haut').π α ∈
    range (p1hmJ haut haut' hs) ↔ ∃ β : (t4gCat Ob haut).Obj, Nonempty (StableMap.Iso α.1 β.1) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨β, rfl⟩ := (t4gCat Ob haut).toGroupoidStr.surjective_π x
    obtain ⟨f⟩ := p1hm_π_iff.1 hx
    exact ⟨β, ⟨f.symm⟩⟩
  · rintro ⟨β, ⟨f⟩⟩
    exact ⟨(t4gCat Ob haut).π β, p1hm_π_iff.2 ⟨f.symm⟩⟩

/-- The map is onto if every object of `𝒞'` is isomorphic to one of `𝒞`. -/
theorem p1hmJ_surjective (h : ∀ α : (t4gCat Ob' haut').Obj, ∃ β : (t4gCat Ob haut).Obj,
    Nonempty (StableMap.Iso α.1 β.1)) : Surjective (p1hmJ haut haut' hs) := fun x => by
  obtain ⟨α, rfl⟩ := (t4gCat Ob' haut').toGroupoidStr.surjective_π x
  exact (p1hmJ_mem_range hs).2 (h α)

variable {κ κ' : Type*} {Φ : κ → (t4gCat Ob haut).Uniformizer}
  {Φ' : κ' → (t4gCat Ob' haut').Uniformizer}

lemma p1hmJ_eq_iff {i : κ} {j : κ'} {q : (Φ i).O} {q' : (Φ' j).O} :
    p1hmJ haut haut' hs (p1hmπ Φ i q) = p1hmπ Φ' j q' ↔
      Nonempty (StableMap.Iso ((Φ i).obj q).1 ((Φ' j).obj q').1) := p1hm_π_iff

/-- **In the charts the map `|𝒞| → |𝒞'|` is given by sc-diffeomorphisms between open sets**: near
`q ∈ O_i` with `J[Φ_i(q)] = [Φ'_j(q')]` it is `[Φ_i(x)] ↦ [Φ'_j(τ x)]`. -/
theorem p1hmJ_chart (hL : ∀ i j, P1hmLocT (Φ i) (Φ' j)) {i : κ} {j : κ'} {q : (Φ i).O}
    {q' : (Φ' j).O} (h : p1hmJ haut haut' hs (p1hmπ Φ i q) = p1hmπ Φ' j q') :
    ∃ (V : Set (Φ i).O) (τ : (Φ i).O → (Φ' j).O) (g : (Φ' j).O → (Φ i).O), IsOpen V ∧ q ∈ V ∧
      τ q = q' ∧ (Φ i).P.IsScDiffeoOn (Φ' j).P τ g V (τ '' V) ∧
      ∀ x ∈ V, p1hmJ haut haut' hs (p1hmπ Φ i x) = p1hmπ Φ' j (τ x) := by
  obtain ⟨V, τ, g, hV, hq, hτ, hi, hd⟩ := hL i j q q' ((p1hmJ_eq_iff hs).1 h)
  exact ⟨V, τ, g, hV, hq, hτ, hd, fun x hx => (p1hmJ_eq_iff hs).2 (hi x hx)⟩

/-- **`|𝒞| → |𝒞'|` is an open embedding** if all charts of `Φ` are compatible with all charts of
`Φ'`. -/
theorem p1hmJ_isOpenEmbedding (hcov : P1hmCov Φ) (hcov' : P1hmCov Φ')
    (hL : ∀ i j, P1hmLocT (Φ i) (Φ' j)) :
    @Topology.IsOpenEmbedding _ _ (p1hmTop Φ) (p1hmTop Φ') (p1hmJ haut haut' hs) := by
  let _ := p1hmTop Φ
  let _ := p1hmTop Φ'
  refine .of_continuous_injective_isOpenMap ?_ (p1hmJ_injective hs) ?_
  · refine continuous_def.2 fun W hW => p1hm_isOpen_iff.2 fun i =>
      isOpen_iff_forall_mem_open.2 fun q hq => ?_
    obtain ⟨j, q', hq'⟩ := hcov'.surj (p1hmJ haut haut' hs (p1hmπ Φ i q))
    obtain ⟨V, τ, g, hV, hqV, hτ, hd, hc⟩ := p1hmJ_chart hs hL hq'.symm
    refine ⟨V ∩ τ ⁻¹' (p1hmπ Φ' j ⁻¹' W), fun x hx => ?_,
      hd.isScSmoothOn.continuousOn.isOpen_inter_preimage hV (p1hm_isOpen_iff.1 hW j), hqV, ?_⟩
    · change p1hmJ haut haut' hs (p1hmπ Φ i x) ∈ W
      rw [hc x hx.1]
      exact hx.2
    · change p1hmπ Φ' j (τ q) ∈ W
      rw [hτ, hq']
      exact hq
  · intro W hW
    refine p1hm_isOpen_iff.2 fun j => isOpen_iff_forall_mem_open.2 fun q' hq' => ?_
    obtain ⟨z, hz, he⟩ := hq'
    obtain ⟨i, q, rfl⟩ := hcov.surj z
    obtain ⟨V, τ, g, hV, hqV, hτ, hd, hc⟩ := p1hmJ_chart hs hL he
    have ho : IsOpen (V ∩ p1hmπ Φ i ⁻¹' W) := hV.inter (p1hm_isOpen_iff.1 hW i)
    have hd' := hd.restrict ho inter_subset_left
    refine ⟨τ '' (V ∩ p1hmπ Φ i ⁻¹' W), ?_, ?_, hτ ▸ mem_image_of_mem τ ⟨hqV, hz⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hx.2, hc x hx.1⟩
    · rw [hd'.image_eq]
      exact hd'.isOpen_target

/-- **`|𝒞| → |𝒞'|` is an open embedding for the natural topologies** of any transition data. -/
theorem p1hmJ_natTop (hcov : P1hmCov Φ) (hcov' : P1hmCov Φ') (hΦ : P1hmLoc Φ) (hΦ' : P1hmLoc Φ')
    (hL : ∀ i j, P1hmLocT (Φ i) (Φ' j)) (T : (p1hmUC Φ).TransitionData)
    (T' : (p1hmUC Φ').TransitionData) :
    @Topology.IsOpenEmbedding _ _ ((basicOf _ T).natTop (p1hmHB hcov))
      ((basicOf _ T').natTop (p1hmHB hcov')) (p1hmJ haut haut' hs) := by
  rw [p1hm_natTop hcov hΦ, p1hm_natTop hcov' hΦ']
  exact p1hmJ_isOpenEmbedding hs hcov hcov' hL

/-- **`|𝒞| → |𝒞'|` is a homeomorphism** if the objects of `𝒞` meet all isomorphism classes. -/
theorem p1hmJ_isHomeomorph (hcov : P1hmCov Φ) (hcov' : P1hmCov Φ')
    (hL : ∀ i j, P1hmLocT (Φ i) (Φ' j)) (h : ∀ α : (t4gCat Ob' haut').Obj,
      ∃ β : (t4gCat Ob haut).Obj, Nonempty (StableMap.Iso α.1 β.1)) :
    @IsHomeomorph _ _ (p1hmTop Φ) (p1hmTop Φ') (p1hmJ haut haut' hs) := by
  let _ := p1hmTop Φ
  let _ := p1hmTop Φ'
  have he := p1hmJ_isOpenEmbedding hs hcov hcov' hL
  exact ⟨he.continuous, he.isOpenMap, he.injective, p1hmJ_surjective hs h⟩

end Emb

/-! ## 2. A uniformizer on another full subcategory -/

section Co

variable {S S' : Set (StableMap om m k d)} {hf : ∀ α ∈ S, ∀ β ∈ S, Finite (StableMap.Iso α β)}
  {hf' : ∀ α ∈ S', ∀ β ∈ S', Finite (StableMap.Iso α β)}

/-- **A uniformizer on the full subcategory on `S`** as one on the full subcategory on any `S'` which
contains its objects. -/
def p1hmCo (Ψ : (gwSub S hf).Uniformizer) (h : ∀ x, (Ψ.obj x).1 ∈ S') :
    (gwSub S' hf').Uniformizer where
  O := Ψ.O
  P := Ψ.P
  G := Ψ.G
  act := Ψ.act
  smooth_smul := Ψ.smooth_smul
  functor :=
    { obj := fun x => ⟨(Ψ.obj x).1, h x⟩
      mor := fun p => ⟨(Ψ.mor p).1, by
        have e : (gwGroupoid om m k d).src (Ψ.mor p).1 = (Ψ.obj p.2).1 :=
          congrArg Subtype.val (Ψ.src_mor p)
        rw [e]; exact h _, by
        have e : (gwGroupoid om m k d).tgt (Ψ.mor p).1 = (Ψ.obj (p.1 • p.2)).1 :=
          congrArg Subtype.val (Ψ.tgt_mor p)
        rw [e]; exact h _⟩
      src_mor := fun p => by
        have e : (gwGroupoid om m k d).src (Ψ.mor p).1 = (Ψ.obj p.2).1 :=
          congrArg Subtype.val (Ψ.src_mor p)
        exact Subtype.ext e
      tgt_mor := fun p => by
        have e : (gwGroupoid om m k d).tgt (Ψ.mor p).1 = (Ψ.obj (p.1 • p.2)).1 :=
          congrArg Subtype.val (Ψ.tgt_mor p)
        exact Subtype.ext e
      mor_comp := fun p p' hc => by
        have h' : (gwGroupoid om m k d).src (Ψ.mor p).1 = (gwGroupoid om m k d).tgt (Ψ.mor p').1 := by
          have e1 := congrArg Subtype.val (Ψ.src_mor p)
          have e2 := congrArg Subtype.val (Ψ.tgt_mor p')
          exact e1.trans ((congrArg (fun x => (Ψ.obj x).1) hc).trans e2.symm)
        have e := congrArg Subtype.val (Ψ.functor.mor_comp p p' hc)
        apply Subtype.ext
        simp only [GroupoidStr.fullSub, gwSub, dif_pos h'] at e ⊢
        exact e
      mor_unit := fun x => by
        have e := congrArg Subtype.val (Ψ.functor.mor_unit x)
        exact Subtype.ext e }
  injective_obj x x' e := by
    have e' := congrArg Subtype.val e
    exact Ψ.injective_obj (Subtype.ext e')
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' ψ hs ht => ?_
    have hs' : (gwGroupoid om m k d).src ψ.1 = (Ψ.obj x).1 := congrArg Subtype.val hs
    have ht' : (gwGroupoid om m k d).tgt ψ.1 = (Ψ.obj x').1 := congrArg Subtype.val ht
    let ψ₀ : (gwGroupoid om m k d).morOn S :=
      ⟨ψ.1, by rw [hs']; exact (Ψ.obj x).2, by rw [ht']; exact (Ψ.obj x').2⟩
    obtain ⟨φ, h1, h2, h3⟩ := (GroupoidFunctor.full_iff Ψ.functor).1 Ψ.full x x' ψ₀
      (Subtype.ext hs') (Subtype.ext ht')
    have h3' : (Ψ.functor.mor φ).1 = ψ.1 := congrArg Subtype.val h3
    exact ⟨φ, h1, h2, Subtype.ext h3'⟩
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun φ φ' hs ht he => ?_
    have he' := congrArg Subtype.val he
    exact (GroupoidFunctor.faithful_iff Ψ.functor).1 Ψ.faithful φ φ' hs ht (Subtype.ext he')

lemma p1hmCo_obj (Ψ : (gwSub S hf).Uniformizer) (h : ∀ x, (Ψ.obj x).1 ∈ S') (x : Ψ.O) :
    ((p1hmCo (hf' := hf') Ψ h).obj x).1 = (Ψ.obj x).1 := rfl

end Co

/-! ## 3. The category of the images of a family -/

section Ex

variable {ι κ : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (Φ : κ → (t4gCat Ob haut).Uniformizer)

/-- The objects of the chart `i`. -/
def p1hmObR (i : κ) : Set (StableMap om m k d) := range fun x => ((Φ i).obj x).1

theorem p1hmObR_sub : ⋃ i, p1hmObR Φ i ⊆ ⋃ i, Ob i := by
  refine iUnion_subset fun i => ?_
  rintro _ ⟨x, rfl⟩
  exact ((Φ i).obj x).2

theorem p1hmObR_haut : ∀ α ∈ ⋃ i, p1hmObR Φ i, ∀ g : StableMap.Iso α α,
    g = StableMap.Iso.refl α := fun α hα => haut α (p1hmObR_sub Φ hα)

theorem p1hmObR_fin (i : κ) : ∀ α ∈ p1hmObR Φ i, ∀ β ∈ p1hmObR Φ i,
    Finite (StableMap.Iso α β) := fun _ hα _ hβ =>
  t4gOb_finite Ob haut _ (p1hmObR_sub Φ (mem_iUnion.2 ⟨i, hα⟩)) _
    (p1hmObR_sub Φ (mem_iUnion.2 ⟨i, hβ⟩))

/-- **The chart `i` as a uniformizer on the category of its objects.** -/
def p1hmEx (i : κ) : (gwSub (p1hmObR Φ i) (p1hmObR_fin Φ i)).Uniformizer :=
  p1hmCo (Φ i) fun x => ⟨x, rfl⟩

/-- **The family `Φ` on the full subcategory on the objects of its charts.** -/
abbrev p1hmEP : κ → (t4gCat (p1hmObR Φ) (p1hmObR_haut Φ)).Uniformizer :=
  t4gPsi (p1hmObR Φ) (p1hmObR_haut Φ) (p1hmObR_fin Φ) (p1hmEx Φ)

/-- **Every object of the chart `i` is `Φ_i(x)` for some `x`.** -/
theorem p1hmEP_hsurj (i : κ) (α : (gwSub (p1hmObR Φ i) (p1hmObR_fin Φ i)).Obj) :
    ∃ x, (p1hmEx Φ i).obj x = α := by
  obtain ⟨_, x, rfl⟩ := α
  exact ⟨x, rfl⟩

/-- **Every object of the category is an object of a chart.** -/
theorem p1hmEP_obj (α : (t4gCat (p1hmObR Φ) (p1hmObR_haut Φ)).Obj) :
    ∃ i x, (p1hmEP Φ i).obj x = α := by
  obtain ⟨α, hα⟩ := α
  obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hα
  exact ⟨i, x, rfl⟩

theorem p1hmEP_cov : P1hmCov (p1hmEP Φ) := fun α => by
  obtain ⟨i, x, rfl⟩ := p1hmEP_obj Φ α
  exact ⟨i, x, ⟨StableMap.Iso.refl _⟩⟩

variable {Φ}

theorem p1hmEP_hG (hG : ∀ i, Subsingleton (Φ i).G) (i : κ) : Subsingleton (p1hmEP Φ i).G := hG i

theorem p1hmEP_hSC (h : ∀ i, SecondCountableTopology (Φ i).O) (i : κ) :
    SecondCountableTopology (p1hmEP Φ i).O := h i

/-- The charts of `p1hmEP Φ` are compatible with the charts of `Φ`. -/
theorem p1hmEP_loc (hL : P1hmLoc Φ) (i j : κ) : P1hmLocT (p1hmEP Φ i) (Φ j) :=
  p1hm_localTrans_iff.1 (hL i j)

theorem p1hmEP_hL (hL : P1hmLoc Φ) : P1hmLoc (p1hmEP Φ) := fun i j =>
  p1hm_localTrans_iff.2 (by
    have h := p1hm_localTrans_iff.1 (hL i j)
    exact h)

theorem p1hmEP_closed (h : P1hmClosed Φ) : P1hmClosed (p1hmEP Φ) := h

theorem p1hmEP_count (h : P1hmCount Φ) : P1hmCount (p1hmEP Φ) := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, fun α => h ⟨α.1, p1hmObR_sub Φ α.2⟩⟩

theorem p1hmEP_pf (h : P1hmPF Φ) : P1hmPF (p1hmEP Φ) := fun z => by
  refine (h (p1hmJ (p1hmObR_haut Φ) haut (p1hmObR_sub Φ) z)).subset ?_
  rintro i ⟨x, rfl⟩
  exact ⟨x, rfl⟩

/-- **The category of the images has the same orbit space**: if `Φ` covers, `[α] ↦ [α]` is a
homeomorphism, given in the charts by the identity of `O_i`. -/
theorem p1hmEP_isHomeomorph (hL : P1hmLoc Φ) (hcov : P1hmCov Φ) :
    @IsHomeomorph _ _ (p1hmTop (p1hmEP Φ)) (p1hmTop Φ)
      (p1hmJ (p1hmObR_haut Φ) haut (p1hmObR_sub Φ)) ∧
    ∀ i x, p1hmJ (p1hmObR_haut Φ) haut (p1hmObR_sub Φ) (p1hmπ (p1hmEP Φ) i x) = p1hmπ Φ i x := by
  refine ⟨p1hmJ_isHomeomorph _ (p1hmEP_cov Φ) hcov (p1hmEP_loc hL) fun α => ?_, fun _ _ => rfl⟩
  obtain ⟨i, x, h⟩ := hcov α
  exact ⟨(p1hmEP Φ i).obj x, h⟩

section Main

variable (hG : ∀ i, Subsingleton (Φ i).G) (hL : P1hmLoc Φ)
  (hSC : ∀ i, SecondCountableTopology (Φ i).O) (hct : P1hmCount Φ) (hcl : P1hmClosed Φ)
  (hf : P1hmPF Φ)

local notation "UE" => t4gUC (p1hmObR Φ) (p1hmObR_haut Φ) (p1hmObR_fin Φ) (p1hmEx Φ)

include hG hL in
/-- **Memoir Theorem 3.13** for `t4gUC` on the category of the images. -/
theorem p1hmEP_theorem_3_13 : Theorem_3_13 (UE) (t4gCS _ _ _ _) :=
  p1hm_theorem_3_13 (Φ := p1hmEP Φ) (p1hmEP_hG hG) (p1hmEP_hL hL)

include hf in
/-- **`PointFinite`** for `t4gUC` on the category of the images. -/
theorem p1hmEP_pointFinite : PointFinite (UE) := p1hm_pointFinite (p1hmEP_pf hf)

variable (Φ) in
/-- **Memoir Proposition 3.10** for `t4gUC` on the category of the images. -/
theorem p1hmEP_hB : (UE).HasClassUniformizers := p1hmHB (p1hmEP_cov Φ)

include hG hL hSC hct hcl in
/-- **Memoir Theorem 3.22** for `t4gUC` on the category of the images. -/
theorem p1hmEP_theorem_3_22 (T : (UE).TransitionData) : Theorem_3_22 (UE) T :=
  p1hm_theorem_3_22 (p1hmEP_hG hG) (p1hmEP_hL hL) (p1hmEP_hSC hSC) (p1hmEP_count hct)
    (p1hmEP_closed hcl) T

include hG hL hSC hct in
/-- **Second countability** for `t4gUC` on the category of the images. -/
theorem p1hmEP_sc (T : (UE).TransitionData) : Theorem_1_6_sc (UE) T (p1hmEP_hB Φ) :=
  p1hm_theorem_1_6_sc (p1hmEP_hG hG) (p1hmEP_hL hL) (p1hmEP_hSC hSC) (p1hmEP_count hct) T

include hSC hct hcl in
/-- **The polyfold structure in the form of `t4gUC`** for a point-finite family with any index
type: the conclusion of `t4g_polyfold_structure`. -/
theorem p1hmEP_polyfold :
    ∃ (hm : @MetrizableSpace (t4gCat (p1hmObR Φ) (p1hmObR_haut Φ)).OrbitSpace
        ((basicOf (UE) (gwTransitionData (p1hmEP_theorem_3_13 hG hL) t4g_csClosed
          (p1hmEP_pointFinite hf))).natTop (p1hmEP_hB Φ))),
      (basicOf (UE) (gwTransitionData (p1hmEP_theorem_3_13 hG hL) t4g_csClosed
        (p1hmEP_pointFinite hf))).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf (UE) (gwTransitionData (p1hmEP_theorem_3_13 hG hL)
        t4g_csClosed (p1hmEP_pointFinite hf))).toGCTOfMetrizable (p1hmEP_hB Φ)
          hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure (p1hmEP_hB Φ) (p1hmEP_theorem_3_13 hG hL) t4g_csClosed
    (p1hmEP_pointFinite hf) (p1hmEP_theorem_3_22 hG hL hSC hct hcl _)
    (p1hmEP_sc hG hL hSC hct _) (t4g_tangentFaithful hG) (t4g_locallyFaithful hG)

end Main

end Ex

end GWMemoir
