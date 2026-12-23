import GWMemoir.P1Kh4
import GWMemoir.P1Ke4

/-!
# Theorem 1.12 on the space `Z` of all stable maps of the class `[ℙ¹]`: the form of the statement

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6, 1.8, 1.10, 1.11
and 1.12 (pp. 5–9), for genus `0`, three marked points, `Q = ℙ¹ = S²` and the class `[ℙ¹]`.

* `P1khAll`: the classes `[β, ξ]` of all stable maps `β` of a category `t4gCat Ob haut` with a
  `(0,1)`-form `ξ` of class `(2, d)` along `β`;
* **`p1kh_whole`**: the points of the bundle `W` over a locally finite shrinking of a family of
  charts are all these classes, linearly on the fibres, over the space of all classes `[β]`, and the
  section is `∂̄_J`;
* **`p1kh_W_indep`**: hence for two families of charts on the same category and any two shrinkings
  the points of `W` are identified, with their fibres, projections and sections;
* `P1khLe`, `P1keLoc.mono`, `p1kh_cmp_mono`: the comparisons of charts pass to stronger conditions on
  the radii;
* **`P1khInput B Q`**: the comparisons of bundle charts which the theorem needs, in one structure;
  **`P1khInput.of`**: they may be given for different conditions `Q`;
* **`p1kh_theorem_1_12`**: Theorem 1.12 on the space of all stable maps, from `P1khInput B Q`;
* `p1kh_value_indep`, `p1kh_bundle_indep`: the value of the invariant and the points of `W` are the
  same for all choices.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

/-! ## 1. All pairs of a stable map and a form -/

section Forms

variable {d : ℝ}

/-- The spaces of the forms of class `(2, d)` correspond under isomorphisms of stable maps. -/
theorem p1kh_pull_mem {α β : StableMap omS2 3 3 d} (f : α.Iso β) {ξ : Form E2 α.dom}
    (hξ : ξ ∈ p1wiFib α) : f.symm.φ.pullbackForm ξ ∈ p1wiFib β := by
  refine Submodule.span_induction (p := fun ξ _ => f.symm.φ.pullbackForm ξ ∈ p1wiFib β)
    (fun ζ h => Submodule.subset_span (P1WiClass.iso f h)) (p1wiFib β).zero_mem
    (fun _ _ _ _ h1 h2 => (p1wiFib β).add_mem h1 h2)
    (fun r _ _ h => (p1wiFib β).smul_mem r h) hξ

variable {ι : Type} (Ob : ι → Set (StableMap omS2 3 3 d))
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)

/-- The equivalence of the pairs `(β, ξ)`: `(β, ξ) ~ (γ, ζ)` if `ζ ∘ Tf = ξ` for an isomorphism
`f : β ≅ γ`. -/
def p1khAllSetoid : Setoid (Σ β : (t4gCat Ob haut).Obj, p1wiFib β.1) where
  r p q := ∃ f : p.1.1.Iso q.1.1, f.symm.φ.pullbackForm p.2.1 = q.2.1
  iseqv :=
    { refl := fun p => ⟨StableMap.Iso.refl _, p1hp_refl_pull _⟩
      symm := by
        rintro p q ⟨f, hf⟩
        exact ⟨f.symm, hf ▸ pullbackForm_symm_trans f.symm p.2.1⟩
      trans := by
        rintro p q r ⟨f, hf⟩ ⟨g, hg⟩
        exact ⟨f.trans g, by rw [pullbackForm_trans_symm', hf, hg]⟩ }

/-- **The classes `[β, ξ]`** of all stable maps `β` of the category with a `(0,1)`-form `ξ` of class
`(2, d)` along `β`: the set `W` of the memoir (p. 7). -/
def P1khAll : Type 1 := Quotient (p1khAllSetoid Ob haut)

variable {Ob haut}

/-- The class `[β, ξ]`. -/
def p1khAllMk (β : (t4gCat Ob haut).Obj) (ξ : p1wiFib β.1) : P1khAll Ob haut :=
  Quotient.mk (p1khAllSetoid Ob haut) ⟨β, ξ⟩

theorem p1khAllMk_iff {β γ : (t4gCat Ob haut).Obj} {ξ : p1wiFib β.1} {ζ : p1wiFib γ.1} :
    p1khAllMk β ξ = p1khAllMk γ ζ ↔ ∃ f : β.1.Iso γ.1, f.symm.φ.pullbackForm ξ.1 = ζ.1 :=
  Quotient.eq (r := p1khAllSetoid Ob haut)

end Forms

/-! ## 2. The points of `W` -/

section Whole

variable {d : ℝ} {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
  (h : P1hmZH Φ A n) (T : P1hmShr Φ)

/-- An object of the shrunk charts as an object of the whole category. -/
def p1khIn (α : P1khObj h T) : (t4gCat Ob haut).Obj := ⟨α.1, p1hmObR_sub (T.fam h.hG) α.2⟩

/-- The map `[α] ↦ [α]` from the space over the shrunk charts to the space of all objects. -/
abbrev p1khJ : (t4gCat (p1hmObR (T.fam h.hG)) (p1hmObR_haut (T.fam h.hG))).OrbitSpace →
    (t4gCat Ob haut).OrbitSpace :=
  p1hmJ (p1hmObR_haut (T.fam h.hG)) haut (p1hmObR_sub (T.fam h.hG))

/-- Every object of the category is isomorphic to an object of the shrunk charts. -/
theorem p1kh_exists_obj (β : (t4gCat Ob haut).Obj) :
    ∃ α : P1khObj h T, Nonempty (β.1.Iso α.1) := by
  obtain ⟨i, x, g⟩ := T.cov h.hG β
  exact ⟨(p1hmEP (T.fam h.hG) i).obj x, g⟩

/-- **The points of `W` are all classes `[β, ξ]`** of a stable map `β` of the category and a
`(0,1)`-form `ξ` of class `(2, d)` along `β`: there are linear isomorphisms `φ_α` of the fibres
`W_α` with the spaces of these forms, `φ_α(v)` the form which `v` represents, and a bijection `Θ`
of the points of `W` with the classes such that

* `Θ` is `v ↦ [α, φ_α(v)]` on `W_α`;
* `Θ` lies over the map `[α] ↦ [α]` of the space of the shrunk charts onto the space of all objects;
* the value of the section at `α` is `[α, ∂̄_J u]`, with the value `0` of the form at the nodal
  points. -/
def P1khWhole (k' : ℕ) (δ' : ℝ) : Prop :=
  ∃ (φ : ∀ α : P1khObj h T, p1khV h T α ≃ₗ[ℝ] p1wiFib α.1) (Θ : P1khTot h T ≃ P1khAll Ob haut),
    (∀ α v ζ, P1khRepr h T α v ζ.1 ↔ φ α v = ζ) ∧
    (∀ α v, Θ (p1khTotPt h T α v) = p1khAllMk (p1khIn h T α) (φ α v)) ∧
    (∀ (z : P1khTot h T) (β : (t4gCat Ob haut).Obj) (ξ : p1wiFib β.1), Θ z = p1khAllMk β ξ →
      p1khJ h T (p1khProj h T z) = (t4gCat Ob haut).π β) ∧
    (∀ α, (φ α (p1khDbar h T k' δ' α)).1 = p1wiOff α.1.dom (α.1.dbar jStd))

/-- The classes over the shrunk charts among all classes. -/
def p1khClIn : P1khCl h T → P1khAll Ob haut :=
  Quotient.lift (fun p => p1khAllMk (p1khIn h T p.1) p.2) fun _ _ e => p1khAllMk_iff.2 e

theorem p1khClIn_bijective : Bijective (p1khClIn h T) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y fun p q e => ?_
    have e' : p1khAllMk (p1khIn h T p.1) p.2 = p1khAllMk (p1khIn h T q.1) q.2 := e
    obtain ⟨f, hf⟩ := p1khAllMk_iff.1 e'
    exact Quotient.sound ⟨f, hf⟩
  · intro y
    refine Quotient.inductionOn y fun p => ?_
    obtain ⟨α, ⟨f⟩⟩ := p1kh_exists_obj h T p.1
    refine ⟨p1khMk h T α ⟨_, p1kh_pull_mem f p.2.2⟩, ?_⟩
    exact p1khAllMk_iff.2 ⟨f.symm, pullbackForm_symm_trans f.symm p.2.1⟩

/-- **The points of `W` are all classes `[β, ξ]`**, for every family of charts with `P1khCls` and
every locally finite shrinking. -/
theorem p1kh_whole (H : ∀ i, P1khCls (A i).toB) (k' : ℕ) (δ' : ℝ) : P1khWhole h T k' δ' := by
  obtain ⟨-, φ, Θ, h1, -, h3, h4, h5⟩ := p1kh_memoir h H T k' δ'
  refine ⟨φ, Θ.trans (Equiv.ofBijective _ (p1khClIn_bijective h T)), h1, fun α v => ?_,
    fun z β ξ hz => ?_, h5⟩
  · exact congrArg (p1khClIn h T) (h3 α v)
  · obtain ⟨p, hp⟩ := Quotient.exists_rep (Θ z)
    have e : p1khAllMk (p1khIn h T p.1) p.2 = p1khAllMk β ξ :=
      (congrArg (p1khClIn h T) hp).trans hz
    obtain ⟨f, -⟩ := p1khAllMk_iff.1 e
    rw [h4 z p.1 p.2 hp.symm]
    exact p1hm_π_iff.2 ⟨f⟩

end Whole

/-- **The points of `W` do not depend on the charts.**  Let `Φ`, `Φ'` be two families of charts with
bundle data on the same category, with `P1khCls`, and `T`, `T'` locally finite shrinkings.  There is
a bijection of the points of the two bundles over the identity of the space of all classes, which
carries the point of `v ∈ W_α` to the point of `w ∈ W'_β` if, for an isomorphism `f : α ≅ β`, the
vector `v` represents `ξ` and `w` represents `ξ ∘ Tf⁻¹`; it carries the values of `∂̄_J` to the
values of `∂̄_J`. -/
theorem p1kh_W_indep {d : ℝ} {ι κ κ' : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ} (h : P1hmZH Φ A n)
    (T : P1hmShr Φ) (H : ∀ i, P1khCls (A i).toB)
    {Φ' : κ' → (t4gCat Ob haut).Uniformizer} {A' : ∀ i, P1hmBd (Φ' i)} {n' : ℕ}
    (h' : P1hmZH Φ' A' n') (T' : P1hmShr Φ') (H' : ∀ i, P1khCls (A' i).toB)
    (k₁ k₂ : ℕ) (δ₁ δ₂ : ℝ) : ∃ Θ : P1khTot h T ≃ P1khTot h' T',
      (∀ z, p1khJ h' T' (p1khProj h' T' (Θ z)) = p1khJ h T (p1khProj h T z)) ∧
      (∀ α β (f : α.1.Iso β.1) v w (ξ : p1wiFib α.1), P1khRepr h T α v ξ.1 →
        P1khRepr h' T' β w (f.symm.φ.pullbackForm ξ.1) →
          Θ (p1khTotPt h T α v) = p1khTotPt h' T' β w) ∧
      ∀ α β, Nonempty (α.1.Iso β.1) →
        Θ (p1khTotPt h T α (p1khDbar h T k₁ δ₁ α)) =
          p1khTotPt h' T' β (p1khDbar h' T' k₂ δ₂ β) := by
  obtain ⟨φ, Θ, a1, a2, a3, a4⟩ := p1kh_whole h T H k₁ δ₁
  obtain ⟨φ', Θ', b1, b2, b3, b4⟩ := p1kh_whole h' T' H' k₂ δ₂
  have key : ∀ α β (f : α.1.Iso β.1) v w, f.symm.φ.pullbackForm (φ α v).1 = (φ' β w).1 →
      (Θ.trans Θ'.symm) (p1khTotPt h T α v) = p1khTotPt h' T' β w := fun α β f v w e => by
    refine Θ'.injective ?_
    rw [Equiv.trans_apply, Equiv.apply_symm_apply, a2, b2]
    exact p1khAllMk_iff.2 ⟨f, e⟩
  refine ⟨Θ.trans Θ'.symm, fun z => ?_, fun α β f v w ξ hv hw => ?_, fun α β ⟨f⟩ => ?_⟩
  · obtain ⟨p, hp⟩ := Quotient.exists_rep (Θ z)
    refine (b3 _ p.1 p.2 ?_).trans (a3 z p.1 p.2 hp.symm).symm
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact hp.symm
  · refine key α β f v w ?_
    rw [(a1 α v ξ).1 hv, (b1 β w ⟨_, p1kh_pull_mem f ξ.2⟩).1 hw]
  · refine key α β f _ _ ?_
    rw [a4, b4, p1wi_off_iso f]

/-! ## 3. The space `Z` -/

/-- **`Z` is the space of all stable maps of the class**, for a family of charts on the category
`p1hmZCat`: the objects over the shrunk charts are stable maps of arithmetic genus `0` with three
marked points and of class `[ℙ¹]`, every such stable map is isomorphic to one of them, and
`[α] ↦ [α]` is a homeomorphism of the orbit space, with its natural topology, onto the space of the
isomorphism classes of all of them, with the topology `p1hmTop Φ` in which all charts of the family
are open. -/
def P1khSpace {κ : Type} {Φ : κ → p1hmZCat.Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
    (h : P1hmZH Φ A n) (T : P1hmShr Φ) : Prop :=
  (∀ a : P1khObj h T, a.1.dom.arithGenus = 0 ∧ P1soClass a.1.dom a.1.u) ∧
  (∀ α : StableMap omS2 3 3 p1zfd, α.dom.arithGenus = 0 → P1soClass α.dom α.u →
    ∃ a : P1khObj h T, Nonempty (α.Iso a.1)) ∧
  ∀ TD, @IsHomeomorph _ _
    ((basicOf (t4gUC _ (p1hmObR_haut (T.fam h.hG)) (p1hmObR_fin _) (p1hmEx _)) TD).natTop
      (p1hmEP_hB _)) (p1hmTop Φ) (p1khJ h T)

theorem p1kh_space {κ : Type} {Φ : κ → p1hmZCat.Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
    (h : P1hmZH Φ A n) (T : P1hmShr Φ) : P1khSpace h T :=
  ⟨fun a => p1hmZ_mem.1 (p1khIn h T a).2,
    fun α h1 h2 => p1kh_exists_obj h T ⟨α, p1hmZ_mem.2 ⟨h1, h2⟩⟩,
    (p1hmZ_shrunk h.hG h.hSC h.hct h.loc h.hcl T).2.2.2.2.2.2⟩

/-! ## 4. The conditions on the radii -/

section Mono

variable {B : P1hiBase} {Q Q' Q'' : P1hiExt B}

/-- The conditions `Q` on the charts imply the conditions `Q'`. -/
structure P1khLe (Q Q' : P1hiExt B) : Prop where
  N : ∀ D, Q.QN D → Q'.QN D
  T : ∀ D, Q.QT D → Q'.QT D
  C : ∀ D, Q.QC D → Q'.QC D

theorem p1kh_le_left (Q Q' : P1hiExt B) : P1khLe (Q.and Q') Q :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

theorem p1kh_le_right (Q Q' : P1hiExt B) : P1khLe (Q.and Q') Q' :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

theorem P1khLe.trans (h : P1khLe Q Q') (h' : P1khLe Q' Q'') : P1khLe Q Q'' :=
  ⟨fun D e => h'.N D (h.N D e), fun D e => h'.T D (h.T D e), fun D e => h'.C D (h.C D e)⟩

/-- The charts with the conditions `Q` among those with the conditions `Q'`. -/
def P1khLe.map (h : P1khLe Q Q') : P1hiIdx B Q → P1hiIdx B Q'
  | .sm u R hR => .sm u R hR
  | .N D a b c => .N D a b (h.N D c)
  | .T D a b c => .T D a b (h.T D c)
  | .C D a l b c => .C D a l b (h.C D c)

/-- The bundle charts are the same. -/
theorem P1khLe.toB (h : P1khLe Q Q') : ∀ i, (p1keBd (h.map i)).toB = (p1keBd i).toB
  | .sm .. => rfl
  | .N .. => rfl
  | .T .. => rfl
  | .C .. => rfl

/-- **The comparison of all pairs of bundle charts passes to stronger conditions on the radii.** -/
theorem P1keLoc.mono (h : P1khLe Q Q') (hL : P1keLoc B Q') : P1keLoc B Q := fun i j => by
  have h1 := hL (h.map i) (h.map j)
  rwa [h.toB, h.toB] at h1

/-- **The comparison with the small families passes to stronger conditions on the radii.** -/
theorem p1kh_cmp_mono (h : P1khLe Q Q') (hc : P1hqCmp (p1keBd (B := B) (Q := Q'))) :
    P1hqCmp (p1keBd (B := B) (Q := Q)) := by
  obtain ⟨σ₀, hc⟩ := hc
  refine ⟨σ₀, fun X hX HX i => ?_⟩
  have h1 := hc X hX HX (h.map i)
  rwa [h.toB] at h1

theorem p1kh_nk_mono (h : P1khLe Q Q') (hQ : P1kcNk Q') : P1kcNk Q := fun D e => hQ D (h.C D e)

end Mono

/-! ## 5. The comparisons of bundle charts -/

/-- **The comparisons of bundle charts on which Theorem 1.12 for the space of all stable maps
rests**, for a choice `B` of the charts around the ghost bubbles and conditions `Q` on the radii:

* `nk`: `Q` contains the bound of the radius at the second node of the chain;
* `loc`: all pairs of bundle charts of the family are comparable, with the strong bundle structures
  and the forms;
* `cmp`: at the solutions the bundle charts are comparable to those of the finite families of
  untwisted charts of small size.

All other conditions of the theorem are proved for every `Q` (`P1khInput.hyp`). -/
structure P1khInput (B : P1hiBase) (Q : P1hiExt B) : Prop where
  nk : P1kcNk Q
  loc : P1keLoc B Q
  cmp : P1hqCmp (p1keBd (B := B) (Q := Q))

/-- **The comparisons may be proved for different conditions on the radii**: then they hold together
for the conjunction with the bound at the second node. -/
theorem P1khInput.of {B : P1hiBase} {Q Q' : P1hiExt B} (h : P1keLoc B Q)
    (hc : P1hqCmp (p1keBd (B := B) (Q := Q'))) : P1khInput B ((p1kcExt B).and (Q.and Q')) where
  nk := p1kcNk_ext.and_left
  loc := h.mono ((p1kh_le_right _ _).trans (p1kh_le_left _ _))
  cmp := p1kh_cmp_mono ((p1kh_le_right _ _).trans (p1kh_le_right _ _)) hc

namespace P1khInput

variable {B : P1hiBase} {Q Q' : P1hiExt B} (I : P1khInput B Q)
include I

/-- The comparisons pass to stronger conditions on the radii. -/
theorem mono (h : P1khLe Q' Q) : P1khInput B Q' :=
  ⟨p1kh_nk_mono h I.nk, I.loc.mono h, p1kh_cmp_mono h I.cmp⟩

/-- **All conditions of Theorem 1.12** for the family of charts of all stable maps. -/
theorem hyp : P1hqHyp (p1hiFam (B := B) (Q := Q)) p1keBd := p1kf_hyp I.nk I.loc I.cmp

theorem zh : P1hmZH (p1hiFam (B := B) (Q := Q)) p1keBd (6 : ℕ) := I.hyp.zh

theorem or : ∀ i : P1hiIdx B Q, P1hpOr (p1keBd i).toB := I.hyp.or

end P1khInput

/-! ## 6. The theorem -/

/-- **HWZ, Memoirs AMS 1179, Theorem 1.12, the case `g = 0`, `m = 3`, `Q = S²`, `A = [ℙ¹]`,
evaluated on `2`-forms, on the space of all stable maps:
`∫ ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = ∫α₁ · ∫α₂ · ∫α₃`.**

*The space.*  `Z` is the space of the isomorphism classes of all stable maps `(S, j, M, D, u)` of
arithmetic genus `0` with three marked points, of class `(3, δ₀)`, in the class `[ℙ¹]`, read through
the area (`P1soClass`).  Its charts are the family `p1hiFam`: the charts at all smooth maps `u`, with
all radii, and the charts with gluing parameters at the maps with a component of area `0` (on which
the map need not be constant) at a marked point (`N`), at the triple point (`T`), and at the maps on
a chain of three spheres (`C`), at all centres.  By `P1khSpace` the space on which the polyfold
structure is built, for a locally finite shrinking `T` of the family, is `Z`.

*The bundle.*  `W → Z` is the strong bundle `p1hmZW`.  By `P1khMemoir` and `P1khWhole` its points are
the classes `[β, ξ]` of a stable map `β` in `Z` and a `(0,1)`-form `ξ` for `jStd` along `β`, which is
`H²_loc` and continuous off the nodal points, of class `(2, δ₀)` at them, with the value `0` there by
convention; the fibres are linearly the spaces of these forms, the isomorphisms of stable maps act by
the pull-back of forms, and the section `p1hmZDbar` is `[β] ↦ [β, ∂̄ β]` for `jStd`.  The topology and
the levels of the fibres are not compared here.

*The orientation.*  There is exactly one continuous orientation `o` of `∂̄` over the sc-smooth points
of `Z` which is the complex orientation at every sc-smooth point with domain `S²` (`P1hpZNat`); it is
invariant under the morphisms (`p1hpZ_inv`).

*The invariant.*  By `P1hqStd`: `∂Z = ∅`, the solution set is compact, the index is `6`, control pairs
exist, for every control pair there are admissible perturbations with the orientation of `o`, and for
all of them the integral of `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` over the perturbed solution set is the
product of the `∫_{S²} α_i`, for all smooth `2`-forms `α_i`; every solution is isomorphic to an object
of `Z`.  By `P1hqJ` the same conclusions hold for a smooth `J` compatible with `ω` when the objects are
read as `ψ ∘ u` with `ψ : (S², jStd) → (S², J)` biholomorphic; the section on `Z` and `W` is the same,
and it is zero at `u` exactly when `ψ ∘ u` is `J`-holomorphic.

*The choices.*  They are the tree charts `B`, the bounds `Q` of the radii, and the shrinking `T`.  For
every `B` and `Q` with `P1khInput B Q` the theorem holds with the same value (`p1kh_value_indep`), and
the points of `W` with their fibres and the section are the same (`p1kh_bundle_indep`).  The topology
does not depend on `Q` (`p1kcTop_eq`) or `T` (`P1khSpace`); the charts for two `Q` are related by
sc-diffeomorphisms (`p1kc_id_chart`); for two `T` the charts are restrictions of the same family.
`P1khInput` passes to stronger bounds (`P1khInput.mono`); it is proved for every `B` with `Q = p1kdAll`
in `p1kk_input` (`GWMemoir.P1Kk13`), where also the bundles for two choices are compared in their
topology and in the charts (`p1kk_W_iso_all`, `GWMemoir.P1Kk14`).

*The centres.*  In the memoir's Definition 3.9 the maps near `u` are `exp_u η`.  At smooth maps the
charts have this form with the local addition `(q, v) ↦ (q + v)/|q + v|` in place of the exponential
map.  In the charts of the types `N`, `T`, `C` a map of the class with a nodal domain is written
`A ∘ u₀` on each component, with `u₀` a fixed map and `A` a family in `PSL(2, ℂ)` depending on the
point of the domain, constant near the nodes, and the maps near it are `A ∘ ex_{u₀} η` with the local
addition `p1NLoc`.

The hypothesis `P1khInput B Q` consists of comparisons of bundle charts only. -/
theorem p1kh_theorem_1_12 {B : P1hiBase} {Q : P1hiExt B} (I : P1khInput B Q) :
    Nonempty (P1hmShr (p1hiFam (B := B) (Q := Q))) ∧
    ∀ T : P1hmShr (p1hiFam (B := B) (Q := Q)), P1khSpace I.zh T ∧
      ∀ (k' : ℕ) (δ' : ℝ), P1khMemoir I.zh T k' δ' ∧ P1khWhole I.zh T k' δ' ∧
        ∃ (o : P1hpZOr I.zh T k' δ') (ho : P1hpZNat I.zh T o),
          (∀ o', P1hpZNat I.zh T o' → o' = o) ∧
          P1hqStd I.zh T (p1hpZ_rep I.zh T I.or o ho) ∧
          ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J),
            Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
              P1hqJ I.zh T (p1hpZ_rep I.zh T I.or o ho) U ((p1jc_tame_iff J).2 hJ) := by
  obtain ⟨h1, h2⟩ := p1hq_theorem_1_12 I.hyp
  exact ⟨h1, fun T => ⟨p1kh_space I.zh T, fun k' δ' =>
    ⟨p1kh_memoir I.zh p1khBd_cls T k' δ', p1kh_whole I.zh T p1khBd_cls k' δ', h2 T k' δ'⟩⟩⟩

/-! ## 7. The choices -/

section Same

open Polyfold.SBLocalization

variable {Y Z Y' Z' : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Y']
  [TopologicalSpace Z'] {p : Y → Z} {p' : Y' → Z'} {c : StrongPolyfoldBundle p}
  {c' : StrongPolyfoldBundle p'}

/-- **Two oriented Fredholm sections with maps to `(S²)³` have the same invariant**: for all control
pairs, all admissible perturbations with the orientations inherited from `o` and `o'`, and all smooth
`2`-forms `α_i` on `S²` the integrals of `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` over the two perturbed
solution sets agree. -/
def P1khSame (s : FredholmSection c) (o : OrientationRep s)
    (ev : ScMap c.polyfold (powClass E2 S2 3)) (s' : FredholmSection c') (o' : OrientationRep s')
    (ev' : ScMap c'.polyfold (powClass E2 S2 3)) : Prop :=
  ∀ (n : Y → ℝ) (V : Set Z), s.1.ControlsCompactness n V →
  ∀ (n' : Y' → ℝ) (V' : Set Z'), s'.1.ControlsCompactness n' V' →
  ∀ P : OrientedPerturbation s.1 5, (P.IsAdmissible n V ∧
    IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P) →
  ∀ P' : OrientedPerturbation s'.1 5, (P'.IsAdmissible n' V' ∧
    IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o' P') →
  ∀ (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2)
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)),
    P.integral (ScMap.pullback ev 6 (p1fmTau α hα)) =
      P'.integral (ScMap.pullback ev' 6 (p1fmTau α hα))

theorem P1jcInv.same {s : FredholmSection c} {o : OrientationRep s}
    {ev : ScMap c.polyfold (powClass E2 S2 3)} {s' : FredholmSection c'} {o' : OrientationRep s'}
    {ev' : ScMap c'.polyfold (powClass E2 S2 3)} (h : P1jcInv s o ev) (h' : P1jcInv s' o' ev') :
    P1khSame s o ev s' o' ev' := fun n V hV n' V' hV' P hP P' hP' α hα =>
  ((h.2.2.2 n V hV).2 P hP α hα).trans ((h'.2.2.2 n' V' hV').2 P' hP' α hα).symm

end Same

/-- **The value of the invariant is the same for all choices**: of the charts `B` around the ghost
bubbles, of the bounds `Q` of the radii, of the shrinkings, of the control pairs and of the
admissible perturbations. -/
theorem p1kh_value_indep {B B' : P1hiBase} {Q : P1hiExt B} {Q' : P1hiExt B'} (I : P1khInput B Q)
    (I' : P1khInput B' Q') (T : P1hmShr (p1hiFam (B := B) (Q := Q)))
    (T' : P1hmShr (p1hiFam (B := B') (Q := Q'))) {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ}
    {o : P1hpZOr I.zh T k₁ δ₁} (ho : P1hpZNat I.zh T o)
    {o' : P1hpZOr I'.zh T' k₂ δ₂} (ho' : P1hpZNat I'.zh T' o') :
    P1khSame (p1hmZDbar I.zh T k₁ δ₁) (p1hpZ_rep I.zh T I.or o ho) (p1hqZev I.zh T)
      (p1hmZDbar I'.zh T' k₂ δ₂) (p1hpZ_rep I'.zh T' I'.or o' ho') (p1hqZev I'.zh T') :=
  P1jcInv.same (p1hq_std I.hyp T o ho).1.2 (p1hq_std I'.hyp T' o' ho').1.2

/-- **The points of `W` are the same for all choices**: for two choices of `B`, `Q` and `T` there is a
bijection of the points of the two bundles over the identity of the set of all classes of stable
maps, which is the identity on the forms and carries `∂̄_J` to `∂̄_J`. -/
theorem p1kh_bundle_indep {B B' : P1hiBase} {Q : P1hiExt B} {Q' : P1hiExt B'} (I : P1khInput B Q)
    (I' : P1khInput B' Q') (T : P1hmShr (p1hiFam (B := B) (Q := Q)))
    (T' : P1hmShr (p1hiFam (B := B') (Q := Q'))) (k₁ k₂ : ℕ) (δ₁ δ₂ : ℝ) :
    ∃ Θ : P1khTot I.zh T ≃ P1khTot I'.zh T',
      (∀ z, p1khJ I'.zh T' (p1khProj I'.zh T' (Θ z)) = p1khJ I.zh T (p1khProj I.zh T z)) ∧
      (∀ α β (f : α.1.Iso β.1) v w (ξ : p1wiFib α.1), P1khRepr I.zh T α v ξ.1 →
        P1khRepr I'.zh T' β w (f.symm.φ.pullbackForm ξ.1) →
          Θ (p1khTotPt I.zh T α v) = p1khTotPt I'.zh T' β w) ∧
      ∀ α β, Nonempty (α.1.Iso β.1) →
        Θ (p1khTotPt I.zh T α (p1khDbar I.zh T k₁ δ₁ α)) =
          p1khTotPt I'.zh T' β (p1khDbar I'.zh T' k₂ δ₂ β) :=
  p1kh_W_indep I.zh T p1khBd_cls I'.zh T' p1khBd_cls k₁ k₂ δ₁ δ₂

end GWMemoir
