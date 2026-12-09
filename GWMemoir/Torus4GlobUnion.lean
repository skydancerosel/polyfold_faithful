import GWMemoir.ReductionsRegularity
import GWMemoir.FibreInstance

/-!
# Several uniformizers with trivial isotropy on one full subcategory of stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9 and 3.11,
Proposition 3.12, Theorem 3.13 (p. 70), Theorems 3.22 and 1.6, read against the 2021 book,
Definition 19.1.3, the Properties (19.3), Definition 19.4.1, Theorems 19.2.2 and 19.5.3.

Let `Ψᵢ`, `i ∈ ι`, be uniformizers on the full subcategories of stable maps on sets `Obᵢ`, each
onto its category and with a trivial group.  If every object of `⋃ Obᵢ` has only the identity as
automorphism, then between two objects of `⋃ Obᵢ` there is at most one isomorphism, every `Ψᵢ` is
a uniformizer on the full subcategory on `⋃ Obᵢ`, and every element of a transition set
`M(Ψᵢ, Ψⱼ)` is determined by its source.  Core-smoothness then reduces to the openness of the
domain of a germ (as in `GWMemoir.Torus4Poly`, `torus4CS_iff`), the uniqueness in Theorem 3.13
holds, and Theorem 3.13 itself is the statement that every `M(Ψᵢ, Ψⱼ)` is, near each of its
points, the graph of an sc-diffeomorphism between open sets (`T4gLocalTrans`): the transition
sets are M-polyfolds and `s`, `t` are local sc-diffeomorphisms.

## What is formalized

* `t4gLiftU`: a uniformizer on the full subcategory on `Ob` is one on the full subcategory on
  every `Ob' ⊇ Ob`.
* `t4gCat`, `t4gPsi`, `t4gUC` (`F(α) = {Ψᵢ : Ψᵢ is at α}`), `t4gUC_hasUniformizers`.
* **`t4g_trans_eq_of_src`**: an element of `M(Ψ, Ψ')` is determined by its source.
* `t4gCS` (openness), **`t4g_csClosed`**, **`t4g_germ_unique`**, **`t4g_pointFinite`** (`ι`
  finite), the faithfulness of the actions.
* **`t4g_theorem_3_13_iff`**: Theorem 3.13 for `t4gCS` holds iff `T4gLocalTrans Ψᵢ Ψⱼ` for all
  `i, j`; the pairs `i = j` hold (`t4g_localTrans_self`).
* **`t4g_theorem_1_6_sc`** (every `Oᵢ` second countable, `ι` finite), for every transition
  data; **`t4g_theorem_3_22_iff`**: Theorem 3.22 iff `Z` is metrizable, iff `Z` is `T₃`.
* **`t4g_polyfold_structure`**: the local transition property for the pairs `i ≠ j` and
  Theorem 3.22 give the polyfold structure on `Z`, with (ZHOU), effective.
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

/-! ## 1. Uniformizers on a larger full subcategory -/

section Lift

/-- The inclusion of full subcategories `Ob ⊆ Ob'`. -/
def t4gIncl {Ob Ob' : Set (StableMap om m k d)} (h : Ob ⊆ Ob') :
    GroupoidFunctor ((gwGroupoid om m k d).fullSub Ob) ((gwGroupoid om m k d).fullSub Ob') where
  obj α := ⟨α.1, h α.2⟩
  mor φ := ⟨φ.1, h φ.2.1, h φ.2.2⟩
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_comp φ ψ hc := by
    have h' : (gwGroupoid om m k d).src φ.1 = (gwGroupoid om m k d).tgt ψ.1 :=
      congrArg Subtype.val hc
    apply Subtype.ext
    simp only [GroupoidStr.fullSub, dif_pos h']
  mor_unit _ := rfl

variable {Ob Ob' : Set (StableMap om m k d)} {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {hfin' : ∀ α ∈ Ob', ∀ β ∈ Ob', Finite (StableMap.Iso α β)}

/-- **A uniformizer on the full subcategory on `Ob` is one on the full subcategory on
`Ob' ⊇ Ob`**: the same `O`, `G`, objects and morphisms. -/
def t4gLiftU (h : Ob ⊆ Ob') (Ψ : (gwSub Ob hfin).Uniformizer) :
    (gwSub Ob' hfin').Uniformizer where
  O := Ψ.O
  P := Ψ.P
  G := Ψ.G
  act := Ψ.act
  smooth_smul := Ψ.smooth_smul
  functor := (t4gIncl h).comp Ψ.functor
  injective_obj x x' e := by
    have e' := congrArg Subtype.val e
    exact Ψ.injective_obj (Subtype.ext e')
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' ψ hs ht => ?_
    have hs' : (gwGroupoid om m k d).src ψ.1 = (Ψ.obj x).1 := congrArg Subtype.val hs
    have ht' : (gwGroupoid om m k d).tgt ψ.1 = (Ψ.obj x').1 := congrArg Subtype.val ht
    let ψ₀ : (gwGroupoid om m k d).morOn Ob :=
      ⟨ψ.1, by rw [hs']; exact (Ψ.obj x).2, by rw [ht']; exact (Ψ.obj x').2⟩
    obtain ⟨φ, h1, h2, h3⟩ := (GroupoidFunctor.full_iff Ψ.functor).1 Ψ.full x x' ψ₀
      (Subtype.ext hs') (Subtype.ext ht')
    have h3' : (Ψ.functor.mor φ).1 = ψ.1 := congrArg Subtype.val h3
    exact ⟨φ, h1, h2, Subtype.ext h3'⟩
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun φ φ' hs ht he => ?_
    have he' := congrArg Subtype.val he
    exact (GroupoidFunctor.faithful_iff Ψ.functor).1 Ψ.faithful φ φ' hs ht (Subtype.ext he')

lemma t4gLiftU_obj (h : Ob ⊆ Ob') (Ψ : (gwSub Ob hfin).Uniformizer) (x : Ψ.O) :
    ((t4gLiftU (hfin' := hfin') h Ψ).obj x).1 = (Ψ.obj x).1 := rfl

end Lift

/-! ## 2. The category, the uniformizers and the construction -/

section Union

variable {ι : Type} (Ob : ι → Set (StableMap om m k d))
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)

include haut in
/-- **At most one isomorphism `α → β`** for `α` with only the identity as automorphism. -/
lemma t4g_iso_subsingleton {α β : StableMap om m k d} (hα : α ∈ ⋃ i, Ob i) :
    Subsingleton (StableMap.Iso α β) := by
  refine ⟨fun f g => ?_⟩
  have e := haut α hα (f.trans g.symm)
  calc f = (f.trans g.symm).trans g := by
        rw [StableMap.Iso.trans_assoc, StableMap.Iso.symm_trans, StableMap.Iso.trans_refl]
    _ = g := by rw [e, StableMap.Iso.refl_trans]

include haut in
lemma t4gOb_finite : ∀ α ∈ ⋃ i, Ob i, ∀ β ∈ ⋃ i, Ob i, Finite (StableMap.Iso α β) :=
  fun _ hα β _ => by
    have := t4g_iso_subsingleton Ob haut (β := β) hα
    exact Finite.of_subsingleton

/-- **The full subcategory of stable maps on `⋃ Obᵢ`.** -/
abbrev t4gCat : GroupoidalCategory.{1} := gwSub (⋃ i, Ob i) (t4gOb_finite Ob haut)

variable {Ob haut}

/-- **Two morphisms of `t4gCat` with the same source and target are equal.** -/
theorem t4gCat_mor_ext {φ ψ : (t4gCat Ob haut).Mor}
    (hs : (t4gCat Ob haut).toGroupoidStr.src φ = (t4gCat Ob haut).toGroupoidStr.src ψ)
    (ht : (t4gCat Ob haut).toGroupoidStr.tgt φ = (t4gCat Ob haut).toGroupoidStr.tgt ψ) :
    φ = ψ := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨⟨α', β', f'⟩, hα', hβ'⟩ := ψ
  have e1 : α = α' := congrArg Subtype.val hs
  have e2 : β = β' := congrArg Subtype.val ht
  subst e1 e2
  have : f = f' := (t4g_iso_subsingleton Ob haut hα).elim f f'
  subst this
  rfl

/-- **An element of `M(Ψ, Ψ')` is determined by its source**, for `Ψ'` with a trivial group. -/
theorem t4g_trans_eq_of_src {Φ Φ' : (t4gCat Ob haut).Uniformizer} [Subsingleton Φ'.G]
    {a b : Φ.Trans Φ'} (h : a.src = b.src) : a = b := by
  set G := (t4gCat Ob haut).toGroupoidStr
  have hsa : G.src (G.inv a.mor) = Φ'.obj a.tgt := (G.src_inv _).trans a.tgt_mor
  have hc : G.src b.mor = G.tgt (G.inv a.mor) := by
    rw [G.tgt_inv, b.src_mor, a.src_mor, h]
  have hs : G.src (G.comp b.mor (G.inv a.mor)) = Φ'.obj a.tgt := (G.src_comp _ _ hc).trans hsa
  have ht : G.tgt (G.comp b.mor (G.inv a.mor)) = Φ'.obj b.tgt :=
    (G.tgt_comp _ _ hc).trans b.tgt_mor
  obtain ⟨g, hg, -⟩ := Φ'.exists_smul_eq_mor hs ht
  have hg1 : g = 1 := Subsingleton.elim _ _
  rw [hg1, one_smul] at hg
  refine GroupoidStr.TransitionSet.ext h (t4gCat_mor_ext ?_ ?_) hg
  · rw [a.src_mor, b.src_mor, h]
  · rw [a.tgt_mor, b.tgt_mor, hg]

/-- **`(q, q')` are the source and target of an element of `M(Ψ, Ψ')` iff
`Ψ(q) ≅ Ψ'(q')`.** -/
theorem t4g_trans_exists_iff {Φ Φ' : (t4gCat Ob haut).Uniformizer} (q : Φ.O) (q' : Φ'.O) :
    (∃ h : Φ.Trans Φ', h.src = q ∧ h.tgt = q') ↔
      Nonempty (StableMap.Iso (Φ.obj q).1 (Φ'.obj q').1) := by
  constructor
  · rintro ⟨h, rfl, rfl⟩
    have hs : h.mor.1.1 = (Φ.obj h.src).1 := congrArg Subtype.val h.src_mor
    have ht : h.mor.1.2.1 = (Φ'.obj h.tgt).1 := congrArg Subtype.val h.tgt_mor
    rw [← hs, ← ht]
    exact ⟨h.mor.1.2.2⟩
  · rintro ⟨f⟩
    exact ⟨⟨q, ⟨⟨_, _, f⟩, (Φ.obj q).2, (Φ'.obj q').2⟩, q', rfl, rfl⟩, rfl, rfl⟩

/-- The element `(q, f, q')` of `M(Ψ, Ψ')` for an isomorphism `f : Ψ(q) → Ψ'(q')`. -/
def t4gTr {Φ Φ' : (t4gCat Ob haut).Uniformizer} (q : Φ.O) (q' : Φ'.O)
    (f : StableMap.Iso (Φ.obj q).1 (Φ'.obj q').1) : Φ.Trans Φ' :=
  ⟨q, ⟨⟨_, _, f⟩, (Φ.obj q).2, (Φ'.obj q').2⟩, q', rfl, rfl⟩

variable (Ob haut) in
/-- **`M(Ψ, Ψ')` near each of its points is the graph of an sc-diffeomorphism between open
sets** (the transition set is an M-polyfold, `s` and `t` are local sc-diffeomorphisms): for every
`h ∈ M(Ψ, Ψ')` there are an open `V ∋ s(h)` and an sc-diffeomorphism `τ` of `V` onto an open set
with `τ(s h) = t h` and `Ψ(q) ≅ Ψ'(τ q)` on `V`. -/
def T4gLocalTrans (Φ Φ' : (t4gCat Ob haut).Uniformizer) : Prop :=
  ∀ h : Φ.Trans Φ', ∃ (V : Set Φ.O) (τ : Φ.O → Φ'.O) (g : Φ'.O → Φ.O),
    IsOpen V ∧ h.src ∈ V ∧ τ h.src = h.tgt ∧
    (∀ q ∈ V, Nonempty (StableMap.Iso (Φ.obj q).1 (Φ'.obj (τ q)).1)) ∧
    Φ.P.IsScDiffeoOn Φ'.P τ g V (τ '' V)

/-- **The pairs `(Ψ, Ψ)`**: `τ = id`. -/
theorem t4g_localTrans_self (Φ : (t4gCat Ob haut).Uniformizer) [Subsingleton Φ.G] :
    T4gLocalTrans Ob haut Φ Φ := by
  intro h
  have hst : h.tgt = h.src := by
    have e : h = Φ.hat (1, h.src) := t4g_trans_eq_of_src rfl
    rw [e]
    exact one_smul _ _
  refine ⟨univ, id, id, isOpen_univ, mem_univ _, hst.symm, fun q _ =>
    ⟨StableMap.Iso.refl _⟩, ?_⟩
  rw [image_id]
  exact ⟨Φ.P.isScSmoothMap_id, Φ.P.isScSmoothMap_id,
    mapsTo_id _, mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl⟩

variable (Ob haut)
variable (hfin : ∀ i, ∀ α ∈ Ob i, ∀ β ∈ Ob i, Finite (StableMap.Iso α β))
  (Ψ : ∀ i, (gwSub (Ob i) (hfin i)).Uniformizer)

/-- **The uniformizer `Ψᵢ` on `t4gCat`.** -/
abbrev t4gPsi (i : ι) : (t4gCat Ob haut).Uniformizer := t4gLiftU (subset_iUnion Ob i) (Ψ i)

/-- **The uniformizer construction** `F(α) = {Ψᵢ : Ψᵢ is at α}` (2021 Definition 19.1.3). -/
def t4gUC : (t4gCat Ob haut).UniformizerConstruction where
  F α := {Φ | ∃ i, Φ = t4gPsi Ob haut hfin Ψ i ∧ (t4gPsi Ob haut hfin Ψ i).IsAt α}
  isAt _ _ := by
    rintro ⟨i, rfl, h⟩
    exact h

variable {Ob haut hfin Ψ}

/-- **Memoir Proposition 3.10**: every object is in the image of some `Ψᵢ`. -/
theorem t4gUC_hasUniformizers
    (hsurj : ∀ i, ∀ α : (gwSub (Ob i) (hfin i)).Obj, ∃ x, (Ψ i).obj x = α) :
    (t4gUC Ob haut hfin Ψ).HasUniformizers := by
  rintro ⟨α, hα⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hα
  obtain ⟨x, hx⟩ := hsurj i ⟨α, hi⟩
  have hx' : ((Ψ i).obj x).1 = α := congrArg Subtype.val hx
  exact ⟨t4gPsi Ob haut hfin Ψ i, i, rfl, x, Subtype.ext hx'⟩

theorem t4gUC_unif (Φ : (t4gUC Ob haut hfin Ψ).Unif) : ∃ i, Φ.1 = t4gPsi Ob haut hfin Ψ i := by
  obtain ⟨_, _, i, h, -⟩ := Φ
  exact ⟨i, h⟩

theorem t4gUC_subsingleton (hG : ∀ i, Subsingleton (Ψ i).G) (Φ : (t4gUC Ob haut hfin Ψ).Unif) :
    Subsingleton Φ.1.G := by
  obtain ⟨i, e⟩ := t4gUC_unif Φ
  rw [e]
  exact hG i

/-! ## 3. Core-smoothness, Theorem 3.13 and point-finiteness -/

variable (Ob haut hfin Ψ) in
/-- **Core-smoothness for `t4gUC`**: the domain of the germ is open.  Every transition is
determined by its source (`t4g_trans_eq_of_src`), so this is all that the uniqueness in
Theorem 3.13 asks for. -/
def t4gCS : CSPred (t4gUC Ob haut hfin Ψ) := fun _ _ _ V => IsOpen V

/-- **`CSClosed`** for `t4gCS`. -/
theorem t4g_csClosed : CSClosed (t4gUC Ob haut hfin Ψ) (t4gCS Ob haut hfin Ψ) where
  hat _ _ := isOpen_univ
  transl _ _ _ _ _ h := h
  inv _ _ _ _ _ _ _ _ hd := hd.isOpen_target
  comp _ _ _ _ _ _ _ _ _ _ h1 h1' _ _ hc := hc.isOpen_inter_preimage h1 h1'

/-- **Uniqueness in Theorem 3.13**: two germs through `h` agree on the intersection of their
domains. -/
theorem t4g_germ_unique (hG : ∀ i, Subsingleton (Ψ i).G) (Φ Φ' : (t4gUC Ob haut hfin Ψ).Unif)
    (h : Φ.1.Trans Φ'.1) (V₁ : Set Φ.1.O) (Φ₁ : Φ.1.O → Φ.1.Trans Φ'.1) (V₂ : Set Φ.1.O)
    (Φ₂ : Φ.1.O → Φ.1.Trans Φ'.1)
    (g₁ : IsTransGerm (t4gUC Ob haut hfin Ψ) (t4gCS Ob haut hfin Ψ) Φ Φ' h V₁ Φ₁)
    (g₂ : IsTransGerm (t4gUC Ob haut hfin Ψ) (t4gCS Ob haut hfin Ψ) Φ Φ' h V₂ Φ₂) :
    ∃ W : Set Φ.1.O, IsOpen W ∧ h.src ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ EqOn Φ₁ Φ₂ W := by
  have := t4gUC_subsingleton hG Φ'
  exact ⟨V₁ ∩ V₂, g₁.1.inter g₂.1, ⟨g₁.2.1, g₂.2.1⟩, subset_rfl, fun z hz =>
    t4g_trans_eq_of_src ((g₁.2.2.2.1 z hz.1).trans (g₂.2.2.2.1 z hz.2).symm)⟩

/-- A germ from the local transition property. -/
def t4gGerm {Φ Φ' : (t4gCat Ob haut).Uniformizer} (h : Φ.Trans Φ') (V : Set Φ.O)
    (τ : Φ.O → Φ'.O) (hV : ∀ q ∈ V, Nonempty (StableMap.Iso (Φ.obj q).1 (Φ'.obj (τ q)).1))
    (q : Φ.O) : Φ.Trans Φ' := by
  classical
  exact if hq : q ∈ V then t4gTr q (τ q) (hV q hq).some else h

/-- **Theorem 3.13 for one pair from the local transition property.** -/
theorem t4g_exists_germ (hG : ∀ i, Subsingleton (Ψ i).G) (Φ Φ' : (t4gUC Ob haut hfin Ψ).Unif)
    (hL : T4gLocalTrans Ob haut Φ.1 Φ'.1) (h : Φ.1.Trans Φ'.1) :
    ∃ V Φg, IsTransGerm (t4gUC Ob haut hfin Ψ) (t4gCS Ob haut hfin Ψ) Φ Φ' h V Φg := by
  have := t4gUC_subsingleton hG Φ'
  obtain ⟨V, τ, g, hVo, hsV, hτs, hiso, hd⟩ := hL h
  have hsrc : ∀ q ∈ V, (t4gGerm h V τ hiso q).src = q := fun q hq => by
    simp only [t4gGerm, dif_pos hq]
    rfl
  have htgt : EqOn τ (fun q => (t4gGerm h V τ hiso q).tgt) V := fun q hq => by
    simp only [t4gGerm, dif_pos hq]
    rfl
  refine ⟨V, t4gGerm h V τ hiso, hVo, hsV, t4g_trans_eq_of_src (hsrc _ hsV), hsrc, ⟨g, ?_⟩, hVo⟩
  rw [← htgt.image_eq]
  exact hd.congr_left htgt

/-- The local transition property from a germ. -/
theorem t4g_localTrans_of_germ (Φ Φ' : (t4gUC Ob haut hfin Ψ).Unif)
    (H : ∀ h : Φ.1.Trans Φ'.1,
      ∃ V Φg, IsTransGerm (t4gUC Ob haut hfin Ψ) (t4gCS Ob haut hfin Ψ) Φ Φ' h V Φg) :
    T4gLocalTrans Ob haut Φ.1 Φ'.1 := by
  intro h
  obtain ⟨V, Φg, hVo, hsV, hΦs, hsrc, ⟨g, hd⟩, -⟩ := H h
  refine ⟨V, fun q => (Φg q).tgt, g, hVo, hsV, by change (Φg h.src).tgt = h.tgt; rw [hΦs],
    fun q hq => ?_, hd⟩
  have := (t4g_trans_exists_iff q (Φg q).tgt).1 ⟨Φg q, hsrc q hq, rfl⟩
  exact this

/-- **Memoir Theorem 3.13 for `t4gUC` is the local transition property of all pairs.** -/
theorem t4g_theorem_3_13_iff (hG : ∀ i, Subsingleton (Ψ i).G) :
    Theorem_3_13 (t4gUC Ob haut hfin Ψ) (t4gCS Ob haut hfin Ψ) ↔
      ∀ i j, T4gLocalTrans Ob haut (t4gPsi Ob haut hfin Ψ i) (t4gPsi Ob haut hfin Ψ j) := by
  constructor
  · intro H i j h
    -- `Ψᵢ` need not be at an object (an empty `Obᵢ`); then `M(Ψᵢ, Ψⱼ)` is empty.
    have hi : ∃ α, t4gPsi Ob haut hfin Ψ i ∈ (t4gUC Ob haut hfin Ψ).F α :=
      ⟨(t4gPsi Ob haut hfin Ψ i).obj h.src, i, rfl, h.src, rfl⟩
    have hj : ∃ α, t4gPsi Ob haut hfin Ψ j ∈ (t4gUC Ob haut hfin Ψ).F α :=
      ⟨(t4gPsi Ob haut hfin Ψ j).obj h.tgt, j, rfl, h.tgt, rfl⟩
    exact t4g_localTrans_of_germ ⟨_, hi⟩ ⟨_, hj⟩ (fun h' => (H ⟨_, hi⟩ ⟨_, hj⟩ h').1) h
  · intro hL Φ Φ' h
    obtain ⟨i, ei⟩ := t4gUC_unif Φ
    obtain ⟨j, ej⟩ := t4gUC_unif Φ'
    have hL' : T4gLocalTrans Ob haut Φ.1 Φ'.1 := by
      rw [ei, ej]
      exact hL i j
    exact ⟨t4g_exists_germ hG Φ Φ' hL' h, fun V₁ Φ₁ V₂ Φ₂ g₁ g₂ =>
      t4g_germ_unique hG Φ Φ' h V₁ Φ₁ V₂ Φ₂ g₁ g₂⟩

/-- **Theorem 3.13 from the local transition property of the pairs `i ≠ j`.** -/
theorem t4g_theorem_3_13 (hG : ∀ i, Subsingleton (Ψ i).G)
    (hL : ∀ i j, i ≠ j →
      T4gLocalTrans Ob haut (t4gPsi Ob haut hfin Ψ i) (t4gPsi Ob haut hfin Ψ j)) :
    Theorem_3_13 (t4gUC Ob haut hfin Ψ) (t4gCS Ob haut hfin Ψ) := by
  refine (t4g_theorem_3_13_iff hG).2 fun i j => ?_
  by_cases hij : i = j
  · subst hij
    have : Subsingleton (t4gPsi Ob haut hfin Ψ i).G := hG i
    exact t4g_localTrans_self (Ob := Ob) (haut := haut) (t4gPsi Ob haut hfin Ψ i)
  · exact hL i j hij

/-- **The family is point-finite** for a finite index set. -/
theorem t4g_pointFinite [Finite ι] : PointFinite (t4gUC Ob haut hfin Ψ) := fun _ _ => by
  let S := {i : ι // ∃ α, t4gPsi Ob haut hfin Ψ i ∈ (t4gUC Ob haut hfin Ψ).F α}
  refine (Set.finite_range fun i : S => (⟨t4gPsi Ob haut hfin Ψ i.1, i.2⟩ :
    (t4gUC Ob haut hfin Ψ).Unif)).subset fun Φ' _ => ?_
  obtain ⟨i, e⟩ := t4gUC_unif Φ'
  have hi : ∃ α, t4gPsi Ob haut hfin Ψ i ∈ (t4gUC Ob haut hfin Ψ).F α := e ▸ Φ'.2
  exact ⟨⟨i, hi⟩, Subtype.ext e.symm⟩

theorem t4g_tangentFaithful (hG : ∀ i, Subsingleton (Ψ i).G) :
    ∀ (α : (t4gCat Ob haut).Obj), ∀ Φ ∈ (t4gUC Ob haut hfin Ψ).F α,
      ∀ y : Φ.P.SmoothLevel, IsTangentFaithfulAt Φ y := by
  rintro α Φ ⟨i, rfl, -⟩ y g _ _
  have := hG i
  exact Subsingleton.elim (α := (Ψ i).G) _ _

theorem t4g_locallyFaithful (hG : ∀ i, Subsingleton (Ψ i).G) :
    ∀ (α : (t4gCat Ob haut).Obj), ∀ Φ ∈ (t4gUC Ob haut hfin Ψ).F α, IsLocallyFaithful Φ := by
  rintro α Φ ⟨i, rfl, -⟩ g _ _
  have := hG i
  exact Subsingleton.elim (α := (Ψ i).G) _ _

end Union

/-! ## 4. Second countability, Theorem 3.22 and the polyfold structure -/

section Cover

/-- **A space covered by the images of finitely many second countable spaces under continuous
open maps is second countable.** -/
theorem t4g_secondCountable_of_finite {ι Z : Type*} [Finite ι] [TopologicalSpace Z]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    {f : ∀ i, X i → Z} (hc : ∀ i, Continuous (f i)) (ho : ∀ i, IsOpenMap (f i))
    (hs : ∀ z, ∃ i x, f i x = z) : SecondCountableTopology Z := by
  have hb : ∀ i, ∃ b : Set (Set (X i)), b.Countable ∧ IsTopologicalBasis b := fun i => by
    obtain ⟨b, hbc, -, hb⟩ := exists_countable_basis (X i)
    exact ⟨b, hbc, hb⟩
  choose b hbc hbB using hb
  have hB : IsTopologicalBasis (⋃ i, image (f i) '' b i) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro u hu
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hu
      exact ho i _ ((hbB i).isOpen hs)
    · intro z u hzu hu
      obtain ⟨i, x, rfl⟩ := hs z
      obtain ⟨s, hs', hxs, hsu⟩ :=
        (hbB i).exists_subset_of_mem_open (show x ∈ f i ⁻¹' u from hzu) (hu.preimage (hc i))
      exact ⟨f i '' s, mem_iUnion.2 ⟨i, s, hs', rfl⟩, ⟨x, hxs, rfl⟩, image_subset_iff.2 hsu⟩
  exact hB.secondCountableTopology (countable_iUnion fun i => (hbc i).image _)

end Cover

section Struct

variable {ι : Type} [Finite ι] {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hfin : ∀ i, ∀ α ∈ Ob i, ∀ β ∈ Ob i, Finite (StableMap.Iso α β)}
  {Ψ : ∀ i, (gwSub (Ob i) (hfin i)).Uniformizer}
  (hsurj : ∀ i, ∀ α : (gwSub (Ob i) (hfin i)).Obj, ∃ x, (Ψ i).obj x = α)
  (hSC : ∀ i, SecondCountableTopology (Ψ i).O)

local notation "UU" => t4gUC Ob haut hfin Ψ
include hsurj in
/-- Proposition 3.10 for `t4gUC`, in the form used by Chapter 19. -/
theorem t4gHB : (UU).HasClassUniformizers := (t4gUC_hasUniformizers hsurj).hasClassUniformizers

include hSC in
/-- **Memoir Theorem 1.6, second countability, for `t4gUC`**, for every transition data: `Z` is
covered by the open images `|Ψᵢ(Oᵢ)|` of the second countable `Oᵢ`. -/
theorem t4g_theorem_1_6_sc (T : (UU).TransitionData) : Theorem_1_6_sc (UU) T (t4gHB hsurj) := by
  let _ := (basicOf (UU) T).natTop (t4gHB hsurj)
  let S := {i : ι // ∃ α, t4gPsi Ob haut hfin Ψ i ∈ (UU).F α}
  let P : S → (UU).Unif := fun i => ⟨t4gPsi Ob haut hfin Ψ i.1, i.2⟩
  have : ∀ i : S, SecondCountableTopology (P i).1.O := fun i => hSC i.1
  refine t4g_secondCountable_of_finite (f := fun i : S => fun q : (P i).1.O =>
      (t4gCat Ob haut).π ((P i).1.obj q))
    (fun i => ((basicOf (UU) T).isOrbitChart_unif (t4gHB hsurj) (P i)).continuous)
    (fun i => ((basicOf (UU) T).isOrbitChart_unif (t4gHB hsurj) (P i)).isOpenMap) fun z => ?_
  obtain ⟨⟨α, hα⟩, rfl⟩ := (t4gCat Ob haut).toGroupoidStr.surjective_π z
  obtain ⟨i, hi⟩ := mem_iUnion.1 hα
  obtain ⟨x, hx⟩ := hsurj i ⟨α, hi⟩
  have hx' : ((Ψ i).obj x).1 = α := congrArg Subtype.val hx
  have he : (t4gPsi Ob haut hfin Ψ i).obj x = ⟨α, hα⟩ := Subtype.ext hx'
  exact ⟨⟨i, _, i, rfl, x, rfl⟩, x, congrArg (t4gCat Ob haut).π he⟩

include hSC in
/-- **Theorem 3.22 for `t4gUC` is the metrizability of `Z`, and its being `T₃`**, for every
transition data (Proposition 19.4.2, Theorem 19.4.6, Proposition 19.4.7, Urysohn). -/
theorem t4g_theorem_3_22_iff (T : (UU).TransitionData) :
    (Theorem_3_22 (UU) T ↔ @MetrizableSpace _ ((basicOf (UU) T).natTop (t4gHB hsurj))) ∧
      (Theorem_3_22 (UU) T ↔ @T3Space _ ((basicOf (UU) T).natTop (t4gHB hsurj))) := by
  let _ := (basicOf (UU) T).natTop (t4gHB hsurj)
  have hsc := t4g_theorem_1_6_sc hsurj hSC T
  have h1 : Theorem_3_22 (UU) T ↔ MetrizableSpace (t4gCat Ob haut).OrbitSpace :=
    ⟨fun h => metrizable_of_theorem_3_22 (UU) T (t4gHB hsurj) h hsc, fun hm =>
      ((basicOf (UU) T).proposition_19_4_2_one_iff_two (t4gHB hsurj)).2
        (((basicOf (UU) T).proposition_19_4_7 (t4gHB hsurj)).1 hm).1⟩
  refine ⟨h1, h1.trans ⟨fun _ => inferInstance, fun _ => ?_⟩⟩
  have : SecondCountableTopology (t4gCat Ob haut).OrbitSpace := hsc
  exact metrizableSpace_of_t3_secondCountable _

include hSC in
/-- **The polyfold structure on `Z` for `t4gUC`** (memoir Theorem 1.6 through
`memoir_polyfold_structure`): the local transition property of the pairs `i ≠ j` and Theorem 3.22
for the resulting transition data give a metrizable `Z` with (ZHOU), effective, with its
polyfold class.  Proposition 3.10, the uniqueness in Theorem 3.13, `CSClosed`, `PointFinite`,
second countability and faithfulness hold. -/
theorem t4g_polyfold_structure (hG : ∀ i, Subsingleton (Ψ i).G)
    (hL : ∀ i j, i ≠ j →
      T4gLocalTrans Ob haut (t4gPsi Ob haut hfin Ψ i) (t4gPsi Ob haut hfin Ψ j))
    (h322 : Theorem_3_22 (UU) (gwTransitionData (t4g_theorem_3_13 hG hL) t4g_csClosed
      t4g_pointFinite)) :
    ∃ (hm : @MetrizableSpace (t4gCat Ob haut).OrbitSpace
        ((basicOf (UU) (gwTransitionData (t4g_theorem_3_13 hG hL) t4g_csClosed
          t4g_pointFinite)).natTop (t4gHB hsurj))),
      (basicOf (UU) (gwTransitionData (t4g_theorem_3_13 hG hL) t4g_csClosed
        t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf (UU) (gwTransitionData (t4g_theorem_3_13 hG hL)
        t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable (t4gHB hsurj)
          hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure (t4gHB hsurj) (t4g_theorem_3_13 hG hL) t4g_csClosed t4g_pointFinite h322
    (t4g_theorem_1_6_sc hsurj hSC _) (t4g_tangentFaithful hG) (t4g_locallyFaithful hG)

end Struct

end GWMemoir
