import GWMemoir.GwIsoPairTrans

/-!
# The two uniformizers `Ψ` and `Ψ'` on one category, and their transition sets

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9, 3.11,
Proposition 3.12 and the set-up of Theorem 3.13 (pp. 67–70), for the family `{Ψ, Ψ'}` near the
self-node of `sphereNode`: `Ψ = gwIsoF_unif` over the core of the anti-gluing at the length
`φ(|a|)` (`GWMemoir.GwIsoFullUnif`; `Ψ'` is built over the fibre of this core over `a₀`, so this
is the family it pairs with) and `Ψ' = gwIsoO_unif_partial` at the glued torus `S_{a₀}`
(`GWMemoir.GwIsoOffUnif`).

* `gwIsoPa_liftU`: a uniformizer for the full subcategory on `Ob` is one for the full
  subcategory on every `Ob' ⊇ Ob` (same `O`, `G`, objects and morphisms).
* `gwIsoPa_cat`: the full subcategory of stable maps on the union of the images of `Ψ` and
  `Ψ'`, with finite isomorphism sets (`gwIsoPa_Ob_finite`); `gwIsoPa_PsiF`, `gwIsoPa_PsiO`: the
  two uniformizers on it, distinct (`gwIsoPa_PsiF_ne_PsiO`).
* `gwIsoPa_UC`: the uniformizer construction `F(α) = {Ψ_i : Ψ_i is at α}`; every object has a
  uniformizer (`gwIsoPa_UC_hasUniformizers`).
* **`gwIsoPa_trans_exists_iff`**: `(q, q')` is the source and target of an element of
  `M(Ψ_i, Ψ_j)` iff `Ψ_i(q) ≅ Ψ_j(q')`.
* **`gwIsoPa_transSet_FF`**, **`gwIsoPa_transSet_OO`**: `M(Ψ, Ψ)` and `M(Ψ', Ψ')` are the
  unions of the graphs of `q ↦ q` and `q ↦ σ ∗ q`.
* **`gwIsoPa_transSet_FO`**, **`gwIsoPa_transSet_OF`**: `M(Ψ, Ψ')` is the union of the graphs
  of `(a, v) ↦ (τ̃(a) - τ₀, w(a, v))` and `(a, v) ↦ (τ̃(a) - τ₀, R w(a, v))` on the set `D`
  (`GWMemoir.GwIsoPairTrans`), and `M(Ψ', Ψ)` is the set of the reversed pairs.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Uniformizers on a larger full subcategory -/

section Lift

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {om : SymplecticForm E E}
  {k : ℕ} {d : ℝ}

/-- **Finitely many isomorphisms `α → β` when `β` has finitely many domain automorphisms.** -/
lemma gwIsoPa_finite_iso {α β : StableMap om 1 k d} (h : Finite (β.dom.Iso β.dom)) :
    Finite (StableMap.Iso α β) := by
  by_cases hne : Nonempty (StableMap.Iso α β)
  · obtain ⟨f₀⟩ := hne
    refine Finite.of_injective (β := β.dom.Iso β.dom) (fun f => f₀.φ.symm.trans f.φ) ?_
    intro f f' e
    refine StableMap.Iso.ext fun x => ?_
    have := congrArg (fun φ : β.dom.Iso β.dom => φ.φ (f₀.φ.φ x)) e
    simpa only [NodalSurface.Iso.trans_apply, NodalSurface.Iso.symm_apply_apply] using this
  · have : IsEmpty (StableMap.Iso α β) := not_nonempty_iff.1 hne
    infer_instance

/-- The inclusion of full subcategories `Ob ⊆ Ob'`. -/
def gwIsoPa_incl {Ob Ob' : Set (StableMap om 1 k d)} (h : Ob ⊆ Ob') :
    GroupoidFunctor ((gwGroupoid om 1 k d).fullSub Ob) ((gwGroupoid om 1 k d).fullSub Ob') where
  obj α := ⟨α.1, h α.2⟩
  mor φ := ⟨φ.1, h φ.2.1, h φ.2.2⟩
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_comp φ ψ hc := by
    have h' : (gwGroupoid om 1 k d).src φ.1 = (gwGroupoid om 1 k d).tgt ψ.1 :=
      congrArg Subtype.val hc
    apply Subtype.ext
    simp only [GroupoidStr.fullSub, dif_pos h']
  mor_unit _ := rfl

variable {Ob Ob' : Set (StableMap om 1 k d)} {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {hfin' : ∀ α ∈ Ob', ∀ β ∈ Ob', Finite (StableMap.Iso α β)}

/-- **A uniformizer on the full subcategory on `Ob` is one on the full subcategory on
`Ob' ⊇ Ob`**: the same `O`, `G`, objects and morphisms. -/
def gwIsoPa_liftU (h : Ob ⊆ Ob') (Ψ : (gwSub Ob hfin).Uniformizer) :
    (gwSub Ob' hfin').Uniformizer where
  O := Ψ.O
  P := Ψ.P
  G := Ψ.G
  act := Ψ.act
  smooth_smul := Ψ.smooth_smul
  functor := (gwIsoPa_incl h).comp Ψ.functor
  injective_obj x x' e := by
    have e' := congrArg Subtype.val e
    exact Ψ.injective_obj (Subtype.ext e')
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' ψ hs ht => ?_
    have hs' : (gwGroupoid om 1 k d).src ψ.1 = (Ψ.obj x).1 := congrArg Subtype.val hs
    have ht' : (gwGroupoid om 1 k d).tgt ψ.1 = (Ψ.obj x').1 := congrArg Subtype.val ht
    let ψ₀ : (gwGroupoid om 1 k d).morOn Ob :=
      ⟨ψ.1, by rw [hs']; exact (Ψ.obj x).2, by rw [ht']; exact (Ψ.obj x').2⟩
    obtain ⟨φ, h1, h2, h3⟩ := (GroupoidFunctor.full_iff Ψ.functor).1 Ψ.full x x' ψ₀
      (Subtype.ext hs') (Subtype.ext ht')
    have h3' : (Ψ.functor.mor φ).1 = ψ.1 := congrArg Subtype.val h3
    exact ⟨φ, h1, h2, Subtype.ext h3'⟩
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun φ φ' hs ht he => ?_
    have he' := congrArg Subtype.val he
    exact (GroupoidFunctor.faithful_iff Ψ.functor).1 Ψ.faithful φ φ' hs ht (Subtype.ext he')

lemma gwIsoPa_liftU_obj (h : Ob ⊆ Ob') (Ψ : (gwSub Ob hfin).Uniformizer) (x : Ψ.O) :
    ((gwIsoPa_liftU (hfin' := hfin') h Ψ).obj x).1 = (Ψ.obj x).1 := rfl

lemma gwIsoPa_liftU_mor (h : Ob ⊆ Ob') (Ψ : (gwSub Ob hfin).Uniformizer) (p : Ψ.G × Ψ.O) :
    ((gwIsoPa_liftU (hfin' := hfin') h Ψ).mor p).1 = (Ψ.mor p).1 := rfl

end Lift

/-! ## 2. Transition sets in a full subcategory of stable maps -/

section TransGen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {om : SymplecticForm E E}
  {k : ℕ} {d : ℝ} {Ob : Set (StableMap om 1 k d)}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}

/-- **`(q, q')` are the source and target of an element of `M(Ψ, Ψ')` iff
`Ψ(q) ≅ Ψ'(q')`.** -/
theorem gwIsoPa_trans_exists_iff {Ψ Ψ' : (gwSub Ob hfin).Uniformizer} (q : Ψ.O) (q' : Ψ'.O) :
    (∃ h : Ψ.Trans Ψ', h.src = q ∧ h.tgt = q') ↔
      Nonempty (StableMap.Iso (Ψ.obj q).1 (Ψ'.obj q').1) := by
  constructor
  · rintro ⟨h, rfl, rfl⟩
    have hs : h.mor.1.1 = (Ψ.obj h.src).1 := congrArg Subtype.val h.src_mor
    have ht : h.mor.1.2.1 = (Ψ'.obj h.tgt).1 := congrArg Subtype.val h.tgt_mor
    rw [← hs, ← ht]
    exact ⟨h.mor.1.2.2⟩
  · rintro ⟨f⟩
    exact ⟨⟨q, ⟨⟨_, _, f⟩, (Ψ.obj q).2, (Ψ'.obj q').2⟩, q', rfl, rfl⟩, rfl, rfl⟩

/-- **Every element of `M(Ψ, Ψ)` is `Ψ̂(g, s(h))`** (Proposition 3.12). -/
theorem gwIsoPa_trans_eq_hat {Ψ : (gwSub Ob hfin).Uniformizer} (h : Ψ.Trans Ψ) :
    ∃ g, h = Ψ.hat (g, h.src) := by
  obtain ⟨⟨g, x⟩, hx⟩ := Ψ.hat_bijective.2 h
  have e : x = h.src := congrArg GroupoidStr.TransitionSet.src hx
  subst e
  exact ⟨g, hx.symm⟩

/-- **`M(Ψ, Ψ)` is the union of the graphs of `q ↦ g ∗ q`.** -/
theorem gwIsoPa_transSet_self (Ψ : (gwSub Ob hfin).Uniformizer) :
    {p : Ψ.O × Ψ.O | ∃ h : Ψ.Trans Ψ, h.src = p.1 ∧ h.tgt = p.2} =
      {p | ∃ g : Ψ.G, p.2 = g • p.1} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨h, rfl, rfl⟩
    obtain ⟨g, hg⟩ := gwIsoPa_trans_eq_hat h
    refine ⟨g, ?_⟩
    change h.tgt = g • h.src
    rw [hg]
    rfl
  · rintro ⟨g, e⟩
    exact ⟨Ψ.hat (g, x), rfl, e.symm⟩

end TransGen

/-! ## 3. The category of the maps `Ψ(a, v)` and `Ψ'(b, w)` -/

section Cat

/-- `sphereNode` is not isomorphic to `(S_a, j_P)`: it has a nodal pair. -/
lemma gwIsoPa_no_iso_SO {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {P : GwIsoTP}
    (f : sphereNode.Iso (gwIsoO_surf ha0 ha P)) : False := by
  have hne : sphereNode.nodes.Nonempty := ⟨s(pt 2, -pt 2), rfl⟩
  have hi := hne.image (Sym2.map f.φ)
  rw [f.nodes] at hi
  exact hi.ne_empty rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "PF" => gwIsoF_Psi om S j hD hS hF hδ0 hδ hβ
local notation "PO" => gwIsoO_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "ACT" => gwIso_actG A S δ h0 hmono

/-- The objects: the maps `Ψ(a, v)` and `Ψ'(b, w)`. -/
def gwIsoPa_Ob : Set (StableMap om 1 3 (δ 0)) :=
  gwIsoF_Ob om S j hD hS hF hδ0 hδ hβ ∪ gwIsoO_Ob om S j hD hS hF hδ0 hβ ha0 ha1

lemma gwIsoPa_Ob_finite : ∀ α ∈ gwIsoPa_Ob om S j hD hS hF hδ0 hδ hβ ha0 ha1,
    ∀ β ∈ gwIsoPa_Ob om S j hD hS hF hδ0 hδ hβ ha0 ha1, Finite (StableMap.Iso α β) := by
  rintro α - β (⟨q, rfl⟩ | ⟨q', rfl⟩)
  · exact gwIsoPa_finite_iso (gwIsoF_finite_dom om S j hD hS hF hδ0 hδ hβ q q)
  · exact gwIsoPa_finite_iso (gwIsoO_finite_dom om S j hD hS hF hδ0 hβ ha0 ha1 q' q')

/-- **The full subcategory of the stable maps `Ψ(a, v)` and `Ψ'(b, w)`.** -/
abbrev gwIsoPa_cat : GroupoidalCategory.{1} :=
  gwSub (gwIsoPa_Ob om S j hD hS hF hδ0 hδ hβ ha0 ha1)
    (gwIsoPa_Ob_finite om S j hD hS hF hδ0 hδ hβ ha0 ha1)

local notation "CP" => gwIsoPa_cat om S j hD hS hF hδ0 hδ hβ ha0 ha1

/-- **`Ψ` on `gwIsoPa_cat`.** -/
def gwIsoPa_PsiF : (CP).Uniformizer :=
  gwIsoPa_liftU subset_union_left (gwIsoF_unif om S j hD hS hF hδ0 hδ hβ)

/-- **`Ψ'` on `gwIsoPa_cat`.** -/
def gwIsoPa_PsiO : (CP).Uniformizer :=
  gwIsoPa_liftU subset_union_right (gwIsoO_unif_partial om S j hD hS hF hδ0 hβ ha0 ha1)

local notation "ΨF" => gwIsoPa_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPa_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1

lemma gwIsoPa_PsiF_obj (x : (ΨF).O) : ((ΨF).obj x).1 = PF x.down := rfl

lemma gwIsoPa_PsiO_obj (x : (ΨO).O) : ((ΨO).obj x).1 = PO x.down := rfl

lemma gwIsoPa_PsiF_mor (g : (ΨF).G) (x : (ΨF).O) :
    ((ΨF).mor (g, x)).1 = gwIsoF_morG om S j hD hS hF hδ0 hδ hβ g.down x.down := rfl

lemma gwIsoPa_PsiO_mor (g : (ΨO).G) (x : (ΨO).O) :
    ((ΨO).mor (g, x)).1 = gwIsoO_morG om S j hD hS hF hδ0 hβ ha0 ha1 g.down x.down := rfl

/-- **`Ψ ≠ Ψ'`**: `Ψ(0, 0)` lies on `sphereNode`, which is no domain of `Ψ'`. -/
theorem gwIsoPa_PsiF_ne_PsiO : ΨF ≠ ΨO := by
  have key : ∀ U : (CP).Uniformizer, U = ΨO →
      (∃ x : U.O, (U.obj x).1 = PF (gwIsoF_o0 S j hD hF hδ0 hβ)) → False := by
    rintro U rfl ⟨q', e⟩
    change PO q'.down = PF (gwIsoF_o0 S j hD hF hδ0 hβ) at e
    rw [gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ rfl] at e
    obtain ⟨f⟩ := gwIsoF_iso_of_eq (congrArg StableMap.dom e)
    exact gwIsoPa_no_iso_SO f.symm
  intro h
  exact key _ h ⟨gwIsoF_zero S j hD hF hδ0 hβ, rfl⟩

/-- **The uniformizer construction** `F(α) = {Ψ_i ∈ {Ψ, Ψ'} : Ψ_i is at α}` on `gwIsoPa_cat`. -/
def gwIsoPa_UC : (CP).UniformizerConstruction where
  F α := {U | (U = ΨF ∨ U = ΨO) ∧ U.IsAt α}
  isAt _ _ h := h.2

local notation "UP" => gwIsoPa_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1

/-- Every object of `gwIsoPa_cat` has a uniformizer in `F`. -/
theorem gwIsoPa_UC_hasUniformizers : (UP).HasUniformizers := by
  rintro ⟨α, (⟨q, rfl⟩ | ⟨q', rfl⟩)⟩
  · exact ⟨ΨF, Or.inl rfl, ULift.up q, rfl⟩
  · exact ⟨ΨO, Or.inr rfl, ULift.up q', rfl⟩

theorem gwIsoPa_UC_hasClassUniformizers : (UP).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers
    (gwIsoPa_UC_hasUniformizers om S j hD hS hF hδ0 hδ hβ ha0 ha1)

/-- The members of `F` are `Ψ` and `Ψ'`. -/
lemma gwIsoPa_unif_cases (U : (UP).Unif) : U.1 = ΨF ∨ U.1 = ΨO := by
  obtain ⟨U, α, hU, -⟩ := U
  exact hU

/-- `Ψ` as a member of `F`. -/
def gwIsoPa_unifF : (UP).Unif :=
  ⟨ΨF, (ΨF).obj (gwIsoF_zero S j hD hF hδ0 hβ), Or.inl rfl, _, rfl⟩

/-- `Ψ'` as a member of `F`. -/
def gwIsoPa_unifO : (UP).Unif :=
  ⟨ΨO, (ΨO).obj (ULift.up (gwIsoO_o0 S j hD hF hδ0 hβ ha1)), Or.inr rfl, _, rfl⟩

end Cat

/-! ## 4. The four transition sets -/

section Sets

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "PF" => gwIsoF_Psi om S j hD hS hF hδ0 hδ hβ
local notation "PO" => gwIsoO_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ACT" => gwIso_actG A S δ h0 hmono
local notation "ΨF" => gwIsoPa_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPa_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1

/-- **`M(Ψ, Ψ)`**: the union of the graphs of `q ↦ q` and `q ↦ σ ∗ q`. -/
theorem gwIsoPa_transSet_FF :
    {p : (ΨF).O × (ΨF).O | ∃ h : (ΨF).Trans (ΨF), h.src = p.1 ∧ h.tgt = p.2} =
      {p | ∃ g : (ΨF).G, p.2 = g • p.1} :=
  gwIsoPa_transSet_self _

/-- **`M(Ψ', Ψ')`**: the union of the graphs of `(b, w) ↦ (b, w)` and `(b, w) ↦ (b, R w)`. -/
theorem gwIsoPa_transSet_OO :
    {p : (ΨO).O × (ΨO).O | ∃ h : (ΨO).Trans (ΨO), h.src = p.1 ∧ h.tgt = p.2} =
      {p | ∃ g : (ΨO).G, p.2 = g • p.1} :=
  gwIsoPa_transSet_self _

/-- The source point of an element of `M(Ψ, Ψ')` has `a ≠ 0`. -/
lemma gwIsoPa_FO_ne (q : (ΨF).O) (q' : (ΨO).O)
    (f : StableMap.Iso ((ΨF).obj q).1 ((ΨO).obj q').1) : q.down.1.1 ≠ 0 := by
  intro h
  have e : ((ΨF).obj q).1 = gwIsoU_obj om hD hS hF hδ0 hδ q.down.1.2 :=
    gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ h
  rw [e] at f
  exact gwIsoPa_no_iso_SO f.φ

/-- **`M(Ψ, Ψ')`**: the pairs `((a, v), (b, w))` with `0 < |a|`, `a ∈ W`, `(a, v) ∈ D` and
`(b, w) = (τ̃(a) - τ₀, w(a, v))` or `(τ̃(a) - τ₀, R w(a, v))`. -/
theorem gwIsoPa_transSet_FO :
    {p : (ΨF).O × (ΨO).O | ∃ h : (ΨF).Trans (ΨO), h.src = p.1 ∧ h.tgt = p.2} =
      {p | p.1.down.1.1 ≠ 0 ∧ p.1.down.1.1 ∈ gwIsoPa_W a₀ ∧
        p.1.down.1 ∈ gwIsoPa_D S j hD hF hβ ha0 ha1 ∧
        (p.2.down.1 = gwIsoPa_tmap S j hD hF hβ ha0 ha1 p.1.down.1 ∨
          p.2.down.1 = Prod.map id (ACT (Multiplicative.ofAdd 1) 0)
            (gwIsoPa_tmap S j hD hF hβ ha0 ha1 p.1.down.1))} := by
  ext ⟨q, q'⟩
  rw [mem_ofPred_eq, gwIsoPa_trans_exists_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨f⟩
    have hne := gwIsoPa_FO_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1 q q' f
    have e : ((ΨF).obj q).1 = gwIsoG_obj om hD hS hβ hne
        (gwIsoG_core_lt S j hD hF hδ0 hβ q.down.2) q.down.1.2 :=
      gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ hne
    rw [e] at f
    exact ⟨hne, (gwIsoPa_trans_graph' om S j hD hS hF hδ0 hβ ha0 ha1 hne _ _ q'.down).1 ⟨f⟩⟩
  · rintro ⟨hne, hr⟩
    have e : ((ΨF).obj q).1 = gwIsoG_obj om hD hS hβ hne
        (gwIsoG_core_lt S j hD hF hδ0 hβ q.down.2) q.down.1.2 :=
      gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ hne
    rw [e]
    exact (gwIsoPa_trans_graph' om S j hD hS hF hδ0 hβ ha0 ha1 hne _ _ q'.down).2 hr

/-- **`M(Ψ', Ψ)`** is the set of reversed pairs of `M(Ψ, Ψ')`. -/
theorem gwIsoPa_transSet_OF :
    {p : (ΨO).O × (ΨF).O | ∃ h : (ΨO).Trans (ΨF), h.src = p.1 ∧ h.tgt = p.2} =
      Prod.swap ⁻¹'
        {p : (ΨF).O × (ΨO).O | ∃ h : (ΨF).Trans (ΨO), h.src = p.1 ∧ h.tgt = p.2} := by
  ext ⟨q', q⟩
  simp only [mem_ofPred_eq, mem_preimage, Prod.swap_prod_mk]
  constructor
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨h.inv, rfl, rfl⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨h.inv, rfl, rfl⟩

end Sets

end GWMemoir
