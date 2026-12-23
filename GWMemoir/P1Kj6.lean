import GWMemoir.P1Hm3
import GWMemoir.P1Hk4

/-!
# Adding compatible charts to a covering family of uniformizers

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 3.13, 3.22 and
Definition 3.26, for a category of stable maps with trivial automorphisms.

* **`p1kj_emb`**: sc-smooth maps `F`, `G` of the ambient spaces of two sc-smooth retracts, inverse to
  each other on the retracts, give an sc-diffeomorphism of the first retract onto an open subset of
  the second;
* **`p1kjPull`**: the uniformizer `U ∘ τ` for a uniformizer `U` with trivial group and an
  sc-diffeomorphism `τ` onto an open subset of its domain; `p1kjPull_loc`: it is locally comparable
  with every chart with which `U` is;
* **`p1kj_enlarge`**: a covering family of charts and the family with any set of such charts added
  have the same topology, and the enlarged family satisfies all conditions of the family: trivial
  groups, second countable domains, countably many charts cover, local transitions, closure.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. Open embeddings between retracts -/

section Retract

variable {W₁ W₂ : ScBanach} {C₁ : Set (W₁ 0)} {C₂ : Set (W₂ 0)} {O₁ : Set (W₁ 0)}
  {O₂ : Set (W₂ 0)} (hO₁ : IsScRetract W₁ C₁ O₁) (o₁ : O₁) (hO₂ : IsScRetract W₂ C₂ O₂) (o₂ : O₂)

/-- **An sc-diffeomorphism of `O₁` onto an open subset of `O₂`** from maps of the ambient spaces. -/
theorem p1kj_emb (hC₁ : C₁ = univ) (hC₂ : C₂ = univ) {V : Set (W₁ 0)} (hV : IsOpen V)
    {F : W₁ 0 → W₂ 0} (hF : IsScSmooth V F) {V' : Set (W₂ 0)} (hV' : IsOpen V') {G : W₂ 0 → W₁ 0}
    (hG : IsScSmooth V' G) (hOV : O₁ ⊆ V) (hFO : ∀ x ∈ O₁, F x ∈ O₂ ∧ F x ∈ V')
    (hGO : ∀ y ∈ V', y ∈ O₂ → G y ∈ O₁) (h1 : ∀ x ∈ O₁, G (F x) = x)
    (h2 : ∀ y ∈ V', y ∈ O₂ → F (G y) = y) :
    ∃ (τ : ULift.{1} O₁ → ULift.{1} O₂) (g : ULift.{1} O₂ → ULift.{1} O₁),
      (∀ x, (τ x).down.1 = F x.down.1) ∧
      (saUPolyR hO₁ o₁).IsScDiffeoOn (saUPolyR hO₂ o₂) τ g univ (τ '' univ) := by
  set τ := p1hk4G (O₁ := O₁) (ULift.up o₂) F with hτ
  set g := p1hk4G (O₁ := O₂) (ULift.up o₁) G with hg
  set N' : Set (ULift.{1} O₂) := {x | x.down.1 ∈ V'} with hN'
  have hτs := p1hk4_smoothOn hO₁ o₁ hO₂ o₂ hC₁ (ULift.up o₂) hV hF fun x _ hx => (hFO x hx).1
  have hgs := p1hk4_smoothOn hO₂ o₂ hO₁ o₁ hC₂ (ULift.up o₁) hV' hG hGO
  have e0 : {q : ULift.{1} O₁ | q.down.1 ∈ V} = univ := eq_univ_of_forall fun q => hOV q.down.2
  rw [e0] at hτs
  have hτv : ∀ x, (τ x).down.1 = F x.down.1 := fun x => p1hk4G_val (hFO _ x.down.2).1
  have hgv : ∀ x ∈ N', (g x).down.1 = G x.down.1 := fun x hx => p1hk4G_val (hGO _ hx x.down.2)
  have hτN : ∀ x, τ x ∈ N' := fun x => by
    change (τ x).down.1 ∈ V'
    rw [hτv]; exact (hFO _ x.down.2).2
  have l1 : ∀ x, g (τ x) = x := fun x => ULift.ext _ _ (Subtype.ext (by
    rw [hgv _ (hτN x), hτv]; exact h1 _ x.down.2))
  have l2 : ∀ y ∈ N', τ (g y) = y := fun y hy => ULift.ext _ _ (Subtype.ext (by
    rw [hτv, hgv y hy]; exact h2 _ hy y.down.2))
  have eM : τ '' univ = N' := by
    ext y
    exact ⟨by rintro ⟨x, -, rfl⟩; exact hτN x, fun hy => ⟨g y, trivial, l2 y hy⟩⟩
  refine ⟨τ, g, hτv, ?_⟩
  rw [eM]
  exact
    { isScSmoothOn := hτs
      isScSmoothOn_inv := hgs
      mapsTo := fun x _ => hτN x
      mapsTo_inv := fun y _ => mem_univ _
      left_inv := fun x _ => l1 x
      right_inv := l2 }

end Retract

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}

variable {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-! ## 2. The pulled back uniformizer -/

section Pull

variable (U : (t4gCat Ob haut).Uniformizer) [Subsingleton U.G] {O' : Type 1} [TopologicalSpace O'] [T2Space O']
  [ParacompactSpace O'] (P : MPolyfold O') (τ : O' → U.O) (hτ : Injective τ)

/-- The trivial action. -/
@[instance_reducible] def p1kjAct (O' : Type 1) : MulAction PUnit.{2} O' where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The functor of the pulled back uniformizer. -/
def p1kjPullF (U : (t4gCat Ob haut).Uniformizer) (τ : O' → U.O) : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} O' _ (p1kjAct O')) (t4gCat Ob haut).toGroupoidStr :=
  letI := p1kjAct O'
  { obj := fun z => U.obj (τ z)
    mor := fun p => (t4gCat Ob haut).toGroupoidStr.unit (U.obj (τ p.2))
    src_mor := fun _ => (t4gCat Ob haut).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (t4gCat Ob haut).toGroupoidStr.tgt_unit _
    mor_comp := fun x y hxy => by
      have h' : x.2 = y.2 := hxy
      change (t4gCat Ob haut).toGroupoidStr.unit (U.obj (τ y.2)) =
        (t4gCat Ob haut).toGroupoidStr.comp ((t4gCat Ob haut).toGroupoidStr.unit (U.obj (τ x.2)))
          ((t4gCat Ob haut).toGroupoidStr.unit (U.obj (τ y.2)))
      rw [h']
      exact ((t4gCat Ob haut).toGroupoidStr.unit_comp_of_eq ((t4gCat Ob haut).toGroupoidStr.tgt_unit _)).symm
    mor_unit := by intro z; rfl }

/-- **The uniformizer `U ∘ τ`**, for a uniformizer `U` with trivial group and an injective `τ`. -/
def p1kjPull : (t4gCat Ob haut).Uniformizer where
  O := O'
  P := P
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := p1kjAct O'
  smooth_smul _ := P.isScSmoothMap_id
  functor := p1kjPullF U τ
  injective_obj _ _ e := hτ (U.injective_obj e)
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    have hz : z = z' := hτ (t4g_eq_of_iso (Φ := U)
      ((p1hm_iso_iff (Ob := Ob) (haut := haut)).1 ⟨φ, hs, ht⟩).some)
    subst hz
    refine ⟨(PUnit.unit, z), rfl, rfl, ?_⟩
    exact t4gCat_mor_ext (((t4gCat Ob haut).toGroupoidStr.src_unit _).trans hs.symm)
      (((t4gCat Ob haut).toGroupoidStr.tgt_unit _).trans ht.symm)
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

lemma p1kjPull_obj (z : O') : (p1kjPull U P τ hτ).obj z = U.obj (τ z) := rfl

instance p1kjPull_sub : Subsingleton (p1kjPull U P τ hτ).G :=
  inferInstanceAs (Subsingleton PUnit.{2})

variable {U P τ hτ} {g : U.O → O'} (hd : P.IsScDiffeoOn U.P τ g univ (τ '' univ))

include hd in
/-- **The pulled back chart is locally comparable with `U`.** -/
theorem p1kjPull_loc_self : P1hmLocT (p1kjPull U P τ hτ) U := fun q q' ⟨f⟩ => by
  have e : τ q = q' := t4g_eq_of_iso (Φ := U) f
  exact ⟨univ, τ, g, isOpen_univ, mem_univ _, e, fun x _ => ⟨StableMap.Iso.refl _⟩, hd⟩

include hd in
/-- **The pulled back chart is locally comparable with every chart with which `U` is.** -/
theorem p1kjPull_loc {B : (t4gCat Ob haut).Uniformizer} (h : P1hmLocT U B) :
    P1hmLocT (p1kjPull U P τ hτ) B :=
  (p1kjPull_loc_self hd).trans h fun q _ _ => ⟨τ q, ⟨StableMap.Iso.refl _⟩⟩

end Pull

/-! ## 3. The enlarged family -/

section Enlarge

variable {κ κ' : Type*} {Φ : κ → (t4gCat Ob haut).Uniformizer} {Ψ : κ' → (t4gCat Ob haut).Uniformizer}

/-- **A chart compatible with a family**: it is locally comparable with a chart of the family which
meets all its objects, through an open embedding. -/
def P1kjSub (Φ : κ → (t4gCat Ob haut).Uniformizer) (A : (t4gCat Ob haut).Uniformizer) : Prop :=
  Subsingleton A.G ∧ ∃ i, P1hmLocT A (Φ i) ∧
    (∃ τ : A.O → (Φ i).O, Topology.IsOpenEmbedding τ ∧
      ∀ q, Nonempty (StableMap.Iso (A.obj q).1 ((Φ i).obj (τ q)).1))


lemma p1kj_openEmb {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : MPolyfold X}
    {R : MPolyfold Y} {τ : X → Y} {g : Y → X} (hd : P.IsScDiffeoOn R τ g univ (τ '' univ))
    (hτ : Injective τ) : Topology.IsOpenEmbedding τ := by
  refine .of_continuous_injective_isOpenMap
    (continuousOn_univ.1 hd.isScSmoothOn.continuousOn) hτ fun W hW => ?_
  have h := hd.restrict hW (subset_univ _)
  rw [h.image_eq]
  exact h.isOpen_target

/-- A pulled back chart is compatible with the family. -/
theorem p1kjPull_isSub {i : κ} [Subsingleton (Φ i).G] {O' : Type 1} [TopologicalSpace O']
    [T2Space O'] [ParacompactSpace O'] {P : MPolyfold O'} {τ : O' → (Φ i).O} {hτ : Injective τ}
    {g : (Φ i).O → O'} (hd : P.IsScDiffeoOn (Φ i).P τ g univ (τ '' univ)) :
    P1kjSub Φ (p1kjPull (Φ i) P τ hτ) := by
  exact ⟨inferInstance, i, p1kjPull_loc_self hd, τ, p1kj_openEmb hd hτ,
    fun q => ⟨StableMap.Iso.refl _⟩⟩

variable (hL : P1hmLoc Φ) (hΨ : ∀ j, P1kjSub Φ (Ψ j))

include hL hΨ in
theorem p1kj_loc_new (j : κ') (i : κ) : P1hmLocT (Ψ j) (Φ i) := by
  obtain ⟨-, i₀, h, τ, -, hi⟩ := hΨ j
  exact h.trans (p1hm_localTrans_iff.1 (hL i₀ i)) fun q _ _ => ⟨τ q, hi q⟩

include hL hΨ in
theorem p1kj_loc_newnew (j j' : κ') : P1hmLocT (Ψ j) (Ψ j') := by
  obtain ⟨-, i₀, h, τ, -, hi⟩ := hΨ j
  exact h.trans (p1kj_loc_new hL hΨ j' i₀).symm fun q _ _ => ⟨τ q, hi q⟩

include hL hΨ in
/-- **The local transition property of the enlarged family.** -/
theorem p1kj_loc_sum : P1hmLoc (Sum.elim Φ Ψ) := fun a b => by
  rcases a with i | j <;> rcases b with i' | j'
  · exact hL i i'
  · exact p1hm_localTrans_iff.2 (p1kj_loc_new hL hΨ j' i).symm
  · exact p1hm_localTrans_iff.2 (p1kj_loc_new hL hΨ j i')
  · exact p1hm_localTrans_iff.2 (p1kj_loc_newnew hL hΨ j j')

lemma P1hmCount.sum (h : P1hmCount Φ) : P1hmCount (Sum.elim Φ Ψ) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨Sum.inl '' s, hs.image _, fun α => ?_⟩
  obtain ⟨i, hi, x, f⟩ := h α
  exact ⟨Sum.inl i, mem_image_of_mem _ hi, x, f⟩

include hL hΨ in
/-- **The enlarged family has the same topology.** -/
theorem p1kjTop_eq (hc : P1hmCount Φ) : p1hmTop (Sum.elim Φ Ψ) = p1hmTop Φ :=
  p1hmTop_eq hc.sum.cov hc.cov (fun a i => p1kj_loc_sum hL hΨ a (Sum.inl i))
    fun i a => p1kj_loc_sum hL hΨ (Sum.inl i) a

include hL hΨ in
/-- **All conditions hold for the enlarged family.** -/
theorem p1kj_enlarge (hG : ∀ i, Subsingleton (Φ i).G) (hSC : ∀ i, SecondCountableTopology (Φ i).O)
    (hct : P1hmCount Φ) (hcl : P1hmClosed Φ) :
    p1hmTop (Sum.elim Φ Ψ) = p1hmTop Φ ∧
    (∀ a, Subsingleton (Sum.elim Φ Ψ a).G) ∧ (∀ a, SecondCountableTopology (Sum.elim Φ Ψ a).O) ∧
    P1hmCount (Sum.elim Φ Ψ) ∧ P1hmLoc (Sum.elim Φ Ψ) ∧ P1hmClosed (Sum.elim Φ Ψ) ∧
    ∀ a, @Topology.IsOpenEmbedding _ _ _ (p1hmTop Φ) (p1hmπ (Sum.elim Φ Ψ) a) := by
  have hL' := p1kj_loc_sum hL hΨ
  have hT := p1kjTop_eq hL hΨ hct
  have hG' : ∀ a, Subsingleton (Sum.elim Φ Ψ a).G := fun a => by
    rcases a with i | j
    · exact hG i
    · exact (hΨ j).1
  have hct' : P1hmCount (Sum.elim Φ Ψ) := hct.sum
  refine ⟨hT, hG', fun a => ?_, hct', hL', ?_, fun a => ?_⟩
  · rcases a with i | j
    · exact hSC i
    · obtain ⟨-, i₀, -, τ, hτ, -⟩ := hΨ j
      have := hSC i₀
      exact hτ.isEmbedding.secondCountableTopology
  · refine (p1hm_closed_iff_regular hG' hL' hct'.cov).2 ?_
    rw [hT]
    exact (p1hm_closed_iff_regular hG hL hct.cov).1 hcl
  · rw [← hT]
    exact p1hm_isOpenEmbedding hG' hL' a

end Enlarge

end GWMemoir
