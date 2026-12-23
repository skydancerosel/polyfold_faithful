import GWMemoir.P1WId1

/-!
# The points of `W` as isomorphism classes of pairs `(α, ξ)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8): the elements
of `W` are the classes `[α, ξ]` of pairs of a stable map `α` and a `(0,1)`-form `ξ` along its map,
two pairs being equivalent if an isomorphism `φ : α → α'` satisfies `ξ' ∘ Tφ = ξ`.

Let `M` be a model whose transitions are the pull-back of forms (`P1WiForms M`), and let `S(α)` be
a space of forms along the map of `α`, for every stable map `α`.

* `P1WiFull M S`: `S` is invariant under isomorphisms and every fibre `L_i(x)` is linearly
  isomorphic to `S(Ψ_i(x))` by `v ↦ ζ`, `v` represents `ζ`;
* `p1wiSetoid S`, `P1WiPair`: the pairs `(α, ξ)`, `ξ ∈ S(α)`, and their equivalence;
* `P1WiFull.fibre`: the linear isomorphism `W_α ≃ S(α)` of the fibre over an object `α` of `Z`;
* **`P1WiFull.points`**: the bijection of the points of `W` with the classes `[α, ξ]`, over the
  identity of `Z`, given on `W_α` by `P1WiFull.fibre`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable (M : P1fbModel)

/-! ## 1. The fibre over an object -/

/-- The charts of `Z` of the model. -/
abbrev p1wiΨ := p1gbΨ M.F.D M.tr.trans M.tr.h322

/-- The objects of `Z`: stable maps `α.1`. -/
abbrev P1WiObj : Type 1 := (p1g2GCT M.F.D M.tr.trans M.tr.h322).Obj

/-- The stable map of an object of `Z`. -/
abbrev p1wiMap (α : P1WiObj M) : StableMap omS2 3 3 M.F.D.d := α.1

/-- The fibre `W_α` of `W` over the object `α`. -/
abbrev P1WiFibre (α : P1WiObj M) : Type 1 :=
  mbFibre (p1gb_hcov M.F.D M.tr.trans M.tr.h322) (D := p1gbAllB M.tr.nodal) α

/-- The point of `W` given by `v ∈ W_α`. -/
abbrev p1wiPt (α : P1WiObj M) (v : P1WiFibre M α) : M.WPt :=
  (mbMu (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T).groupoid.π ⟨α, v⟩

/-- The point of `Z` given by the object `α`. -/
abbrev p1wiZPt (α : P1WiObj M) : M.ZPt :=
  (p1g2GCT M.F.D M.tr.trans M.tr.h322).toGroupoidStr.π α

/-- The transition `W_α → W_β` of the fibres. -/
abbrev p1wiTH (α β : P1WiObj M) : P1WiFibre M α →L[ℝ] P1WiFibre M β :=
  mbTH (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T α β

/-- Every object of `Z` is `Ψ_i(x)` for a chart. -/
theorem p1wi_cov (α : P1WiObj M) : ∃ i x, (p1wiΨ M i).obj x = α :=
  p1gb_hcov M.F.D M.tr.trans M.tr.h322 α

/-- **Two objects give the same point of `Z` when their stable maps are isomorphic.** -/
theorem p1wi_z_iff (α β : P1WiObj M) :
    p1wiZPt M α = p1wiZPt M β ↔ Nonempty ((p1wiMap M α).Iso (p1wiMap M β)) := by
  obtain ⟨i, x, rfl⟩ := p1wi_cov M α
  obtain ⟨j, y, rfl⟩ := p1wi_cov M β
  exact p1bt_rel_iff (In := M.tr.trans) (h322 := M.tr.h322) x y

/-- **Two vectors give the same point of `W`** when the objects are isomorphic and the transition
carries one to the other. -/
theorem p1wi_w_iff (α β : P1WiObj M) (v : P1WiFibre M α) (w : P1WiFibre M β) :
    p1wiPt M α v = p1wiPt M β w ↔
      p1wiZPt M α = p1wiZPt M β ∧ p1wiTH M α β v = w := by
  constructor
  · intro h
    obtain ⟨a, ha, hb⟩ := (GroupoidStr.π_eq_π_iff _).1 h
    have hr : p1wiZPt M α = p1wiZPt M β := by
      refine (GroupoidStr.π_eq_π_iff _).2 ⟨a.φ, ?_, ?_⟩
      · rw [← a.2]; exact congrArg Sigma.fst ha
      · exact congrArg Sigma.fst hb
    refine ⟨hr, ?_⟩
    have h1 := mbVal_eq_of_π_eq (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T h
      (mbH (p1gb_hcov M.F.D M.tr.trans M.tr.h322) β)
      (mbQ (p1gb_hcov M.F.D M.tr.trans M.tr.h322) β) (by rw [mbQ_spec]; exact hr)
    exact h1.trans (mbTH_self (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T β w)
  · rintro ⟨hr, rfl⟩
    obtain ⟨φ, rfl, rfl⟩ := (GroupoidStr.π_eq_π_iff _).1 hr
    exact (GroupoidStr.π_eq_π_iff _).2 ⟨(⟨(φ, ⟨_, v⟩), rfl⟩ :
      (mbMu (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T).EMor), rfl, rfl⟩

/-- Every point of `W` is given by a vector of a fibre. -/
theorem p1wi_pt_surj (z : M.WPt) : ∃ α v, p1wiPt M α v = z := by
  induction z using Quotient.inductionOn with | h e => exact ⟨e.1, e.2, rfl⟩

/-- **The vector `v ∈ W_α` represents the form `ξ`** along the map of `α`: in a chart `(i, x)` with
an isomorphism `f : α ≅ Ψ_i(x)`, the representative of `v` represents `ξ ∘ Tf⁻¹`. -/
def P1WiRepAt (α : P1WiObj M) (v : P1WiFibre M α) (ξ : Form E2 (p1wiMap M α).dom) : Prop :=
  ∃ i x, ∃ f : (p1wiMap M α).Iso (p1bz7Ob M.F.D i x),
    (p1wiReal M.tr).Rep i x
      (mbVal (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T i x ⟨α, v⟩) (f.symm.φ.pullbackForm ξ)

section Rep

variable {M} (h : P1WiForms M)

include h in
/-- The relation can be read in every chart. -/
theorem P1WiRepAt.all {α : P1WiObj M} {v : P1WiFibre M α} {ξ : Form E2 (p1wiMap M α).dom}
    (hv : P1WiRepAt M α v ξ) (j) (y : (p1wiΨ M j).O)
    (g : (p1wiMap M α).Iso (p1bz7Ob M.F.D j y)) :
    (p1wiReal M.tr).Rep j y
      (mbVal (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T j y ⟨α, v⟩)
      (g.symm.φ.pullbackForm ξ) := by
  obtain ⟨i, x, f, hf⟩ := hv
  have h1 := h i j x y (f.symm.trans g) _ _ hf
  have e : (f.symm.trans g).symm.φ.pullbackForm (f.symm.φ.pullbackForm ξ) =
      g.symm.φ.pullbackForm ξ := by
    rw [← pullbackForm_trans_symm']
    have e' : f.trans (f.symm.trans g) = g := by
      apply StableMap.Iso.ext
      intro p
      exact congrArg g.φ.φ (f.φ.φ.toEquiv.symm_apply_apply p)
    rw [e']
  rw [e] at h1
  have h2 : M.T.T i j x y (mbVal (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T i x ⟨α, v⟩) =
      mbVal (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T j y ⟨α, v⟩ := by
    refine M.T.T_comp _ _ _ _ _ _ ?_ ?_ v
    · unfold MBRel
      rw [mbQ_spec]
      obtain ⟨i', x', rfl⟩ := p1wi_cov M α
      exact (p1bt_rel_iff (In := M.tr.trans) (h322 := M.tr.h322) x' x).2 ⟨f⟩
    · exact (p1bt_rel_iff (In := M.tr.trans) (h322 := M.tr.h322) x y).2 ⟨f.symm.trans g⟩
  rwa [h2] at h1

include h in
/-- **The transitions of the fibres are the pull-back of forms.** -/
theorem P1WiRepAt.iso {α β : P1WiObj M} {v : P1WiFibre M α} {ξ : Form E2 (p1wiMap M α).dom}
    (hv : P1WiRepAt M α v ξ) (f : (p1wiMap M α).Iso (p1wiMap M β)) :
    P1WiRepAt M β (p1wiTH M α β v) (f.symm.φ.pullbackForm ξ) := by
  obtain ⟨j, y, rfl⟩ := p1wi_cov M β
  refine ⟨j, y, StableMap.Iso.refl _, ?_⟩
  have h1 := hv.all h j y f
  have h2 : mbVal (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T j y
      ⟨(p1wiΨ M j).obj y, p1wiTH M α _ v⟩ =
      mbVal (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T j y ⟨α, v⟩ := by
    refine M.T.T_comp _ _ _ _ _ _ (mb_rel_H _ ((p1wi_z_iff M α _).2 ⟨f⟩)) ?_ v
    unfold MBRel; rw [mbQ_spec]
  rw [h2]
  have e : (StableMap.Iso.refl (p1bz7Ob M.F.D j y)).symm.φ.pullbackForm
      (f.symm.φ.pullbackForm ξ) = f.symm.φ.pullbackForm ξ :=
    NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) _
  exact e.symm ▸ h1

include h in
/-- A form is represented by at most one vector. -/
theorem P1WiRepAt.unique {α : P1WiObj M} {v w : P1WiFibre M α} {ξ : Form E2 (p1wiMap M α).dom}
    (hv : P1WiRepAt M α v ξ) (hw : P1WiRepAt M α w ξ) : v = w := by
  obtain ⟨f⟩ := (p1wi_z_iff M α _).1 (congrArg _
    (mbQ_spec (p1gb_hcov M.F.D M.tr.trans M.tr.h322) α).symm)
  have h1 := (p1wiReal M.tr).uniq _ _ _ _ _ (hv.all h _ _ f) (hw.all h _ _ f)
  exact (M.T.T_self _ _ v).symm.trans (h1.trans (M.T.T_self _ _ w))

end Rep

/-! ## 2. Spaces of forms -/

/-- **The fibres of `W` are the spaces `S(α)` of forms**: `S` is invariant under isomorphisms, and
on every fibre of every chart `v ↦ ζ`, `v` represents `ζ`, is a linear isomorphism
`L_i(x) ≃ S(Ψ_i(x))`. -/
structure P1WiFull (S : ∀ α : StableMap omS2 3 3 M.F.D.d, Submodule ℝ (Form E2 α.dom)) :
    Prop where
  iso : ∀ {α β : P1WiObj M} (f : (p1wiMap M α).Iso (p1wiMap M β)), ∀ ξ ∈ S (p1wiMap M α),
    f.symm.φ.pullbackForm ξ ∈ S (p1wiMap M β)
  chart : ∀ i (x : (p1wiΨ M i).O),
    ∃ e : (p1gbAllB M.tr.nodal i).rep.L x ≃ₗ[ℝ] S (p1bz7Ob M.F.D i x), ∀ v,
      (p1wiReal M.tr).Rep i x v (e v).1

/-- **The pairs `(α, ξ)`**: an object `α` of `Z` and a form `ξ ∈ S(α)` along its map. -/
def P1WiPair (S : ∀ α : StableMap omS2 3 3 M.F.D.d, Submodule ℝ (Form E2 α.dom)) : Type 1 :=
  Σ α : P1WiObj M, S (p1wiMap M α)

/-- **The equivalence of pairs**: `(α, ξ) ~ (β, ζ)` if `ζ ∘ Tf = ξ` for an isomorphism `f : α ≅ β`,
that is `ζ = ξ ∘ Tf⁻¹`. -/
def p1wiSetoid (S : ∀ α : StableMap omS2 3 3 M.F.D.d, Submodule ℝ (Form E2 α.dom)) :
    Setoid (P1WiPair M S) where
  r p q := ∃ f : (p1wiMap M p.1).Iso (p1wiMap M q.1), f.symm.φ.pullbackForm p.2.1 = q.2.1
  iseqv :=
    { refl := fun p => ⟨StableMap.Iso.refl _,
        NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) _⟩
      symm := by
        rintro p q ⟨f, hf⟩
        refine ⟨f.symm, ?_⟩
        rw [← hf]
        exact pullbackForm_symm_trans f.symm p.2.1
      trans := by
        rintro p q r ⟨f, hf⟩ ⟨g, hg⟩
        exact ⟨f.trans g, by rw [pullbackForm_trans_symm', hf, hg]⟩ }

section Pull

variable {M} {S : ∀ α : StableMap omS2 3 3 M.F.D.d, Submodule ℝ (Form E2 α.dom)}

/-- The pull-back `ξ ↦ ξ ∘ Tf⁻¹` as a linear isomorphism `S(α) ≃ S(β)`. -/
def p1wiPull {α β : StableMap omS2 3 3 M.F.D.d} (f : α.Iso β)
    (h1 : ∀ ξ ∈ S α, f.symm.φ.pullbackForm ξ ∈ S β)
    (h2 : ∀ ξ ∈ S β, f.symm.symm.φ.pullbackForm ξ ∈ S α) : S α ≃ₗ[ℝ] S β where
  toFun ξ := ⟨f.symm.φ.pullbackForm ξ.1, h1 _ ξ.2⟩
  invFun ξ := ⟨f.symm.symm.φ.pullbackForm ξ.1, h2 _ ξ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ξ := Subtype.ext (pullbackForm_symm_trans f.symm ξ.1)
  right_inv ξ := Subtype.ext (pullbackForm_symm_trans f ξ.1)

end Pull

namespace P1WiFull

variable {M} {S : ∀ α : StableMap omS2 3 3 M.F.D.d, Submodule ℝ (Form E2 α.dom)}
  (hS : P1WiFull M S) (h : P1WiForms M)

include hS in
/-- **The fibre `W_α` is the space `S(α)`**: a linear isomorphism `v ↦ ξ`, `v` represents `ξ`. -/
theorem exists_fib (α : P1WiObj M) : ∃ e : P1WiFibre M α ≃ₗ[ℝ] S (p1wiMap M α),
    ∀ v, P1WiRepAt M α v (e v).1 := by
  obtain ⟨e, he⟩ := hS.chart (mbH (p1gb_hcov M.F.D M.tr.trans M.tr.h322) α)
    (mbQ (p1gb_hcov M.F.D M.tr.trans M.tr.h322) α)
  obtain ⟨f⟩ := (p1wi_z_iff M α _).1 (congrArg _
    (mbQ_spec (p1gb_hcov M.F.D M.tr.trans M.tr.h322) α).symm)
  refine ⟨e.trans (p1wiPull f.symm (hS.iso f.symm) (hS.iso f)), fun v => ⟨_, _, f, ?_⟩⟩
  have h1 : f.symm.φ.pullbackForm (f.symm.symm.φ.pullbackForm (e v).1) = (e v).1 :=
    pullbackForm_symm_trans f _
  have h2 : mbVal (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T _
      (mbQ (p1gb_hcov M.F.D M.tr.trans M.tr.h322) α) ⟨α, v⟩ = v := M.T.T_self _ _ v
  rw [h2]
  exact h1.symm ▸ he v

/-- **The fibre `W_α` as the space `S(α)`.** -/
def fibre (α : P1WiObj M) : P1WiFibre M α ≃ₗ[ℝ] S (p1wiMap M α) := (exists_fib hS α).choose

theorem fibre_rep (α : P1WiObj M) (v : P1WiFibre M α) : P1WiRepAt M α v (hS.fibre α v).1 :=
  (exists_fib hS α).choose_spec v

include h in
/-- **`v ∈ W_α` represents `ξ ∈ S(α)` exactly when `ξ` is the form of `v`.** -/
theorem rep_iff (α : P1WiObj M) (v : P1WiFibre M α) (ξ : S (p1wiMap M α)) :
    P1WiRepAt M α v ξ.1 ↔ hS.fibre α v = ξ := by
  constructor
  · intro hv
    have h1 := hS.fibre_rep α ((hS.fibre α).symm ξ)
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [hv.unique h h1, LinearEquiv.apply_symm_apply]
  · rintro rfl
    exact hS.fibre_rep α v

include h in
/-- **The forms of the fibres are carried by the isomorphisms.** -/
theorem fibre_iso {α β : P1WiObj M} (f : (p1wiMap M α).Iso (p1wiMap M β)) (v : P1WiFibre M α) :
    (hS.fibre β (p1wiTH M α β v)).1 = f.symm.φ.pullbackForm (hS.fibre α v).1 := by
  have h1 := (hS.fibre_rep α v).iso h f
  exact congrArg Subtype.val ((hS.rep_iff h β _ ⟨_, hS.iso f _ (hS.fibre α v).2⟩).1 h1)

include h in
/-- **Two vectors give the same point of `W` exactly when the pairs of their forms are
equivalent.** -/
theorem pt_iff (α β : P1WiObj M) (v : P1WiFibre M α) (w : P1WiFibre M β) :
    p1wiPt M α v = p1wiPt M β w ↔
      (p1wiSetoid M S).r ⟨α, hS.fibre α v⟩ ⟨β, hS.fibre β w⟩ := by
  rw [p1wi_w_iff, p1wi_z_iff]
  constructor
  · rintro ⟨⟨f⟩, rfl⟩
    exact ⟨f, (hS.fibre_iso h f v).symm⟩
  · rintro ⟨f, hf⟩
    refine ⟨⟨f⟩, (hS.fibre β).injective (Subtype.ext ?_)⟩
    rw [hS.fibre_iso h f v]
    exact hf

/-- **The points of `W` are the classes `[α, ξ]`**, `ξ ∈ S(α)`. -/
def points : M.WPt ≃ Quotient (p1wiSetoid M S) :=
  Equiv.ofBijective
    (Quotient.lift (fun e : (mbMu (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T).EObj =>
        (Quotient.mk (p1wiSetoid M S) ⟨e.1, hS.fibre e.1 e.2⟩ : Quotient (p1wiSetoid M S)))
      fun a b hab => Quotient.sound ((hS.pt_iff h a.1 b.1 a.2 b.2).1 (Quotient.sound hab)))
    ⟨fun a b => by
      obtain ⟨α, v, rfl⟩ := p1wi_pt_surj M a
      obtain ⟨β, w, rfl⟩ := p1wi_pt_surj M b
      exact fun hab => (hS.pt_iff h α β v w).2 (Quotient.exact hab),
    fun q => by
      induction q using Quotient.inductionOn with | h p => ?_
      refine ⟨p1wiPt M p.1 ((hS.fibre p.1).symm p.2), congrArg (Quotient.mk _) ?_⟩
      exact Sigma.ext rfl (heq_of_eq ((hS.fibre p.1).apply_symm_apply p.2))⟩

/-- **On the fibre `W_α` the bijection is `v ↦ [α, ξ]`**, `ξ` the form of `v`. -/
theorem points_pt (α : P1WiObj M) (v : P1WiFibre M α) :
    hS.points h (p1wiPt M α v) = Quotient.mk (p1wiSetoid M S) ⟨α, hS.fibre α v⟩ := rfl

/-- **The bijection covers the identity of `Z`**: a point of `W` over `[α]` goes to the class of a
pair `(α, ξ)`. -/
theorem points_proj (z : M.WPt) (α : P1WiObj M) (ξ : S (p1wiMap M α))
    (hz : hS.points h z = Quotient.mk (p1wiSetoid M S) ⟨α, ξ⟩) :
    (mbMu (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T).proj.orbitMap z = p1wiZPt M α := by
  obtain ⟨β, v, rfl⟩ := p1wi_pt_surj M z
  obtain ⟨f, -⟩ := Quotient.exact hz
  exact (p1wi_z_iff M β α).2 ⟨f⟩

/-- **Uniqueness of the form**: `[α, ξ] = [α, ξ']` only for `ξ = ξ'` (the stable maps of the charts
have no automorphisms except the identity). -/
theorem _root_.GWMemoir.p1wi_pair_inj (α : P1WiObj M) (ξ ξ' : S (p1wiMap M α))
    (hz : Quotient.mk (p1wiSetoid M S) ⟨α, ξ⟩ = Quotient.mk (p1wiSetoid M S) ⟨α, ξ'⟩) : ξ = ξ' := by
  obtain ⟨f, hf⟩ := Quotient.exact hz
  obtain ⟨i, x, rfl⟩ := p1wi_cov M α
  obtain rfl := p1g2_haut M.F.D _ ((p1g2Psi M.F.D i).obj x).2 f
  refine Subtype.ext (Eq.trans ?_ hf)
  exact (NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) _).symm

end P1WiFull

/-! ## 3. The Cauchy–Riemann section -/

/-- The value `∂̄_J α ∈ W_α` of the Cauchy–Riemann section. -/
abbrev p1wiDbar (α : P1WiObj M) : P1WiFibre M α :=
  M.fibRep.dbar (p1ordT.p1gbFibRep_dbarInDom M.F.D M.tr.trans M.tr.h322 M.T M.spec
      (p1gbAll_chartCR M.tr.nodal) 2 M.F.D.d) α

/-- **The value of the section at `α` represents the form `∂̄_J u`**, `u` the map of `α`. -/
theorem p1wi_dbar_rep (α : P1WiObj M) :
    P1WiRepAt M α (p1wiDbar M α) ((p1wiMap M α).dbar jStd) := by
  obtain ⟨f⟩ := (p1wi_z_iff M α _).1 (congrArg _
    (mbQ_spec (p1gb_hcov M.F.D M.tr.trans M.tr.h322) α).symm)
  refine ⟨_, _, f, ?_⟩
  have h1 : f.symm.φ.pullbackForm ((p1wiMap M α).dbar jStd) =
      (p1bz7Ob M.F.D _ (mbQ (p1gb_hcov M.F.D M.tr.trans M.tr.h322) α)).dbar jStd :=
    f.symm.pullbackForm_dbar jStd
  have h2 : p1wiDbar M α = p1gbAllG M.tr.nodal _ (mbQ (p1gb_hcov M.F.D M.tr.trans M.tr.h322) α) :=
    lineFibreRepW_dbar _ _ _ _ _ _ _ _ _ α
  have h3 : mbVal (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T _
      (mbQ (p1gb_hcov M.F.D M.tr.trans M.tr.h322) α) ⟨α, p1wiDbar M α⟩ = p1wiDbar M α :=
    M.T.T_self _ _ _
  have h4 := (p1wiReal M.tr).sec _ (mbQ (p1gb_hcov M.F.D M.tr.trans M.tr.h322) α)
  rw [← h1, ← h2] at h4
  exact h3.symm ▸ h4

end GWMemoir
