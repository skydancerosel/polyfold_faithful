import GWMemoir.P1Kh2

/-!
# The bundle of the `(0,1)`-forms over a family of charts with bundle data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2–1.3 (pp. 7–8) and
Theorem 1.10: the elements of `W` are the classes `[α, ξ]` of pairs of a stable map `α` and a
`(0,1)`-form `ξ` along its map, two pairs being equivalent if an isomorphism `φ : α → α'` satisfies
`ξ' ∘ Tφ = ξ`.

* `P1khPt α Rep`: the conditions on the relation "`v` represents `ζ`" of the fibre over `α`: it is a
  linear bijection onto the space of the forms of class `(2, d)` along `α`; it does not see the
  values at the nodal points; and `∂̄_J u` is of class `(2, d)` off the nodal points;
* `P1khCls A`: these conditions at every point of a bundle chart with forms `A`;
* for charts `Ψ_i` of a GCT whose objects are read as stable maps, with bundle data `D_i` and the
  transitions `T` given by the pull-back of forms (`GWMemoir.p1zbT`):
  - `P1khRepAt α v ξ`: the vector `v ∈ W_α` represents the form `ξ` along `α`;
  - **`p1kh_fib`**: the linear isomorphism `W_α ≃ p1wiFib α`;
  - **`p1kh_fib_iso`**: the transitions of the fibres are the pull-back of forms;
  - **`p1khPoints`**: the bijection of the points of `W` with the classes `[α, ξ]`;
  - **`p1kh_fib_sec`**: the form of the value of the section is `∂̄_J u` off the nodal points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The conditions at a point -/

/-- **The fibre over `α` is the space of the `(0,1)`-forms of class `(2, d)` along `α`**, with the
relation `Rep v ζ`, "`v` represents `ζ`". -/
structure P1khPt {d : ℝ} (α : StableMap omS2 3 3 d) {L : Type*} [AddCommGroup L] [Module ℝ L]
    (Rep : L → Form E2 α.dom → Prop) : Prop where
  cls : P1WiAt α.dom α.u d Rep
  nul : P1WiNul α.dom Rep
  db : P1WiDb α

/-- The conditions are carried along a linear isomorphism of the fibres. -/
theorem P1khPt.of_equiv {d : ℝ} {α : StableMap omS2 3 3 d} {L M : Type*} [AddCommGroup L]
    [Module ℝ L] [AddCommGroup M] [Module ℝ M] {Rep : L → Form E2 α.dom → Prop}
    {Rep' : M → Form E2 α.dom → Prop} (h : P1khPt α Rep) (e : M ≃ₗ[ℝ] L)
    (he : ∀ v ζ, Rep' v ζ ↔ Rep (e v) ζ) : P1khPt α Rep' where
  cls := P1WiAt.congr (Rep := fun v ζ => Rep (e v) ζ)
    { cadd := h.cls.cadd
      csmul := h.cls.csmul
      exi := fun v => h.cls.exi (e v)
      sur := fun ζ hζ => (h.cls.sur ζ hζ).imp' e.symm fun v hv => by rwa [e.apply_symm_apply]
      inj := h.cls.inj
      add := fun h1 h2 h3 h4 => by rw [map_add]; exact h.cls.add h1 h2 h3 h4
      smul := fun r _ _ h1 h2 => by rw [map_smul]; exact h.cls.smul r h1 h2 }
    fun v ζ => (he v ζ).symm
  nul v ζ hv := (he _ _).2 (h.nul _ _ ((he _ _).1 hv))
  db := h.db

/-- **The conditions at every point of a bundle chart with forms.** -/
def P1khCls {d : ℝ} (A : P1zbB d) : Prop := ∀ x, P1khPt (A.ob x) (P1hpRep A x)

/-- **The conditions pass to a nonempty open set.** -/
theorem P1khCls.br {d : ℝ} {A : P1zbB d} (H : P1khCls A) (hA : A.Good) (V : Set A.O) [Nonempty V]
    (hV : IsOpen V) : P1khCls (p1hmBR A V hV) := fun v => by
  obtain ⟨t, ht⟩ := p1hp_fibre (p1hmBR_locAt V hV hA v) (p1hmBR_good V hV hA) hA
  have h1 := ht (StableMap.Iso.refl (A.ob v.1))
  have e1 : ∀ ζ : Form E2 (A.ob v.1).dom, (StableMap.Iso.refl (A.ob v.1)).φ.pullbackForm ζ = ζ :=
    fun ζ => NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
  have e2 : ∀ ζ : Form E2 (A.ob v.1).dom,
      (StableMap.Iso.refl (A.ob v.1)).symm.φ.pullbackForm ζ = ζ := fun ζ => p1hp_refl_pull ζ
  refine P1khPt.of_equiv (α := A.ob v.1) (H v.1) t.toLinearEquiv fun u ζ => ⟨fun hu => ?_,
    fun hu => ?_⟩
  · exact (e2 ζ) ▸ h1.1 u ζ hu
  · have h2 := h1.2 _ ζ hu
    have h3 := (e1 ζ) ▸ h2
    exact (t.symm_apply_apply u) ▸ h3

/-! ## 2. Gluing -/

section Glue

variable {d : ℝ} {C : GCT.{1}} {ι : Type} (Ψ : ι → C.LocalUniformizer)
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  (D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)) (mp : C.Obj → StableMap omS2 3 3 d)
  (Rep : ∀ i (k : (D i).K), Form E2 (mp ((Ψ i).obj ((D i).p k))).dom → Prop)

/-- The stable map over the point `x` of the chart `i`. -/
abbrev p1khOb (i : ι) (x : (Ψ i).O) : StableMap omS2 3 3 d := mp ((Ψ i).obj x)

local notation "𝓸" => p1khOb Ψ mp
local notation "UB" => p1zbU Ψ D (p1khOb Ψ mp) Rep

/-- The representation of forms by the vectors of `L_i(x)`. -/
def p1khR (i : ι) (x : (Ψ i).O) (v : (D i).rep.L x) (ξ : Form E2 (mp ((Ψ i).obj x)).dom) : Prop :=
  P1hpRep (UB i) x (((D i).fiber x).symm v) ξ

variable {Ψ D mp Rep}

/-- **The conditions for the fibres `L_i(x)`.** -/
lemma p1khR_pt {i : ι} (H : P1khCls (UB i)) (x : (Ψ i).O) :
    P1khPt (mp ((Ψ i).obj x)) (p1khR Ψ D mp Rep i x) :=
  let y : (UB i).O := x
  P1khPt.of_equiv (α := 𝓸 i x) (L := (UB i).p ⁻¹' {y}) (H y) ((D i).fiber x).symm.toLinearEquiv
    fun _ _ => Iff.rfl

variable (hob : ∀ i x j y, MBRel Ψ i x j y ↔
    Nonempty ((mp ((Ψ i).obj x)).Iso (mp ((Ψ j).obj y))))
  (hgood : ∀ i, (p1zbU Ψ D (p1khOb Ψ mp) Rep i).Good)
  (hL : ∀ i j, P1zbLoc (p1zbU Ψ D (p1khOb Ψ mp) Rep i) (p1zbU Ψ D (p1khOb Ψ mp) Rep j))

local notation "TT" => p1zbT (Ψ := Ψ) (D := D) (ob := p1khOb Ψ mp) (Rep := Rep) hob hgood hL

/-- **The transitions are the pull-back of forms.** -/
theorem p1khR_T {i j : ι} {x : (Ψ i).O} {y : (Ψ j).O} (f : (𝓸 i x).Iso (𝓸 j y))
    {v : (D i).rep.L x} {ξ : Form E2 (𝓸 i x).dom} (hv : p1khR Ψ D mp Rep i x v ξ) :
    p1khR Ψ D mp Rep j y ((TT).T i j x y v) (f.symm.φ.pullbackForm ξ) := fun f' => by
  have hg := p1zbT_geo (Ψ := Ψ) (D := D) (ob := p1khOb Ψ mp) (Rep := Rep) hob hgood hL ⟨f⟩
  let k := ((D i).fiber x).symm v
  let k' := ((D j).fiber y).symm ((TT).T i j x y v)
  have hk : (D i).p k.1 = x := k.2
  obtain ⟨g⟩ : Nonempty ((𝓸 i x).Iso (𝓸 i ((D i).p k.1))) := by rw [hk]; exact ⟨.refl _⟩
  have h1 := hg k.1 k.2 k'.1 k'.2 (by
    change (D j).fiber y k' = (TT).T i j x y ((D i).fiber x k)
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply])
    (g.symm.trans (f.trans f')) _ (hv g)
  have e1 := p1zb_pull_via g (f.trans f') ξ
  have e2 : (f.trans f').symm.φ.pullbackForm ξ =
      f'.symm.φ.pullbackForm (f.symm.φ.pullbackForm ξ) := pullbackForm_trans_symm' ..
  exact cast (congrArg (Rep j k'.1) (e1.symm.trans e2)) h1

include hgood in
/-- **A form is represented by at most one vector.** -/
lemma p1khR_uniq {i : ι} {x : (Ψ i).O} {v w : (D i).rep.L x} {ξ : Form E2 (𝓸 i x).dom}
    (hv : p1khR Ψ D mp Rep i x v ξ) (hw : p1khR Ψ D mp Rep i x w ξ) : v = w :=
  ((D i).fiber x).symm.injective (P1hpRep.uniq (hgood i) hv hw)

variable (hcov : ∀ α : C.Obj, ∃ i x, (Ψ i).obj x = α)

/-- The fibre `W_α`. -/
abbrev P1khFibre (α : C.Obj) : Type 1 := mbFibre hcov (D := D) α

/-- The transition `W_α → W_β`, the value `μ(φ)` of the functor `W` at a morphism `φ : α → β`. -/
abbrev p1khTH (α β : C.Obj) : P1khFibre (D := D) hcov α →L[ℝ] P1khFibre (D := D) hcov β :=
  mbTH hcov (TT) α β

/-- The points of `W`. -/
abbrev P1khW : Type 1 := (mbMu hcov (TT)).groupoid.OrbitSpace

/-- The point of `W` given by `v ∈ W_α`. -/
abbrev p1khPt (α : C.Obj) (v : P1khFibre (D := D) hcov α) : P1khW hob hgood hL hcov :=
  (mbMu hcov (TT)).groupoid.π ⟨α, v⟩

/-- **The vector `v ∈ W_α` represents the form `ξ`** along `α`: in a chart `(i, x)` with an
isomorphism `f : α ≅ Ψ_i(x)`, the vector which corresponds to `v` represents `ξ ∘ Tf⁻¹`. -/
def P1khRepAt (α : C.Obj) (v : P1khFibre (D := D) hcov α) (ξ : Form E2 (mp α).dom) : Prop :=
  ∃ i x, ∃ f : (mp α).Iso (mp ((Ψ i).obj x)),
    p1khR Ψ D mp Rep i x (mbVal hcov (TT) i x ⟨α, v⟩) (f.symm.φ.pullbackForm ξ)

include hob hcov in
/-- **Two objects give the same point of `Z` when their stable maps are isomorphic.** -/
theorem p1kh_z_iff (α β : C.Obj) :
    C.toGroupoidStr.π α = C.toGroupoidStr.π β ↔ Nonempty ((mp α).Iso (mp β)) := by
  obtain ⟨i, x, rfl⟩ := hcov α
  obtain ⟨j, y, rfl⟩ := hcov β
  exact hob i x j y

/-- **Two vectors give the same point of `W`** when the objects are isomorphic and the transition
carries one to the other. -/
theorem p1kh_w_iff (α β : C.Obj) (v : P1khFibre (D := D) hcov α) (w : P1khFibre (D := D) hcov β) :
    p1khPt hob hgood hL hcov α v = p1khPt hob hgood hL hcov β w ↔
      C.toGroupoidStr.π α = C.toGroupoidStr.π β ∧ p1khTH hob hgood hL hcov α β v = w := by
  constructor
  · intro h
    obtain ⟨a, ha, hb⟩ := (GroupoidStr.π_eq_π_iff _).1 h
    have hr : C.toGroupoidStr.π α = C.toGroupoidStr.π β := by
      refine (GroupoidStr.π_eq_π_iff _).2 ⟨a.φ, ?_, ?_⟩
      · rw [← a.2]; exact congrArg Sigma.fst ha
      · exact congrArg Sigma.fst hb
    refine ⟨hr, ?_⟩
    have h1 := mbVal_eq_of_π_eq hcov (TT) h (mbH hcov β) (mbQ hcov β) (by rw [mbQ_spec]; exact hr)
    exact h1.trans (mbTH_self hcov (TT) β w)
  · rintro ⟨hr, rfl⟩
    obtain ⟨φ, rfl, rfl⟩ := (GroupoidStr.π_eq_π_iff _).1 hr
    exact (GroupoidStr.π_eq_π_iff _).2 ⟨(⟨(φ, ⟨_, v⟩), rfl⟩ : (mbMu hcov (TT)).EMor), rfl, rfl⟩

/-- Every point of `W` is given by a vector of a fibre. -/
theorem p1kh_pt_surj (z : P1khW hob hgood hL hcov) : ∃ α v, p1khPt hob hgood hL hcov α v = z := by
  induction z using Quotient.inductionOn with | h e => exact ⟨e.1, e.2, rfl⟩

/-- The relation can be read in every chart. -/
theorem P1khRepAt.all {α : C.Obj} {v : P1khFibre (D := D) hcov α} {ξ : Form E2 (mp α).dom}
    (hv : P1khRepAt hob hgood hL hcov α v ξ) (j) (y : (Ψ j).O)
    (g : (mp α).Iso (mp ((Ψ j).obj y))) :
    p1khR Ψ D mp Rep j y (mbVal hcov (TT) j y ⟨α, v⟩) (g.symm.φ.pullbackForm ξ) := by
  obtain ⟨i, x, f, hf⟩ := hv
  have h1 := p1khR_T hob hgood hL (f.symm.trans g) hf
  rw [← p1zb_pull_via f g ξ] at h1
  have h2 : (TT).T i j x y (mbVal hcov (TT) i x ⟨α, v⟩) = mbVal hcov (TT) j y ⟨α, v⟩ := by
    refine (TT).T_comp _ _ _ _ _ _ ?_ ((hob i x j y).2 ⟨f.symm.trans g⟩) v
    unfold MBRel
    rw [mbQ_spec]
    exact (p1kh_z_iff hob hcov α _).2 ⟨f⟩
  rwa [h2] at h1

/-- **The transitions of the fibres `W_α` are the pull-back of forms.** -/
theorem P1khRepAt.iso {α β : C.Obj} {v : P1khFibre (D := D) hcov α} {ξ : Form E2 (mp α).dom}
    (hv : P1khRepAt hob hgood hL hcov α v ξ) (f : (mp α).Iso (mp β)) :
    P1khRepAt hob hgood hL hcov β (p1khTH hob hgood hL hcov α β v) (f.symm.φ.pullbackForm ξ) := by
  obtain ⟨j, y, rfl⟩ := hcov β
  refine ⟨j, y, StableMap.Iso.refl _, ?_⟩
  have h1 := hv.all hob hgood hL hcov j y f
  have h2 : mbVal hcov (TT) j y ⟨(Ψ j).obj y, p1khTH hob hgood hL hcov α _ v⟩ =
      mbVal hcov (TT) j y ⟨α, v⟩ := by
    refine (TT).T_comp _ _ _ _ _ _ (mb_rel_H _ ((p1kh_z_iff hob hcov α _).2 ⟨f⟩)) ?_ v
    unfold MBRel; rw [mbQ_spec]
  rw [h2, p1hp_refl_pull]
  exact h1

/-- **A form along `α` is represented by at most one vector of `W_α`.** -/
theorem P1khRepAt.unique {α : C.Obj} {v w : P1khFibre (D := D) hcov α} {ξ : Form E2 (mp α).dom}
    (hv : P1khRepAt hob hgood hL hcov α v ξ) (hw : P1khRepAt hob hgood hL hcov α w ξ) : v = w := by
  obtain ⟨f⟩ := (p1kh_z_iff hob hcov α _).1 (congrArg _ (mbQ_spec hcov α).symm)
  have h1 := p1khR_uniq hgood (hv.all hob hgood hL hcov _ _ f) (hw.all hob hgood hL hcov _ _ f)
  exact ((TT).T_self _ _ v).symm.trans (h1.trans ((TT).T_self _ _ w))

/-! ## 3. The space of the forms -/

/-- **The pairs `(α, ξ)`**: an object `α` of `Z` and a form `ξ` of class `(2, d)` along `α`. -/
def P1khPair (mp : C.Obj → StableMap omS2 3 3 d) : Type 1 := Σ α : C.Obj, p1wiFib (mp α)

/-- **The equivalence of pairs**: `(α, ξ) ~ (β, ζ)` if `ζ ∘ Tf = ξ` for an isomorphism `f : α ≅ β`,
that is `ζ = ξ ∘ Tf⁻¹`. -/
def p1khSetoid (mp : C.Obj → StableMap omS2 3 3 d) : Setoid (P1khPair mp) where
  r p q := ∃ f : (mp p.1).Iso (mp q.1), f.symm.φ.pullbackForm p.2.1 = q.2.1
  iseqv :=
    { refl := fun p => ⟨StableMap.Iso.refl _, p1hp_refl_pull _⟩
      symm := by
        rintro p q ⟨f, hf⟩
        refine ⟨f.symm, ?_⟩
        rw [← hf]
        exact pullbackForm_symm_trans f.symm p.2.1
      trans := by
        rintro p q r ⟨f, hf⟩ ⟨g, hg⟩
        exact ⟨f.trans g, by rw [pullbackForm_trans_symm', hf, hg]⟩ }

variable (H : ∀ i, P1khCls (p1zbU Ψ D (p1khOb Ψ mp) Rep i))

include H hcov in
/-- **For the objects `α` of `Z` the elements of `p1wiFib α` are the forms of class `(2, d)`.** -/
theorem p1kh_mem_fib (α : C.Obj) (ζ : Form E2 (mp α).dom) :
    ζ ∈ p1wiFib (mp α) ↔ P1WiClass (mp α).dom (mp α).u d ζ := by
  obtain ⟨i, x, rfl⟩ := hcov α
  exact p1wi_mem_of_at (α := mp ((Ψ i).obj x)) (p1khR_pt (H i) x).cls ζ

include H hcov in
lemma p1kh_fib_pull {α β : C.Obj} (f : (mp α).Iso (mp β)) {ξ : Form E2 (mp α).dom}
    (hξ : ξ ∈ p1wiFib (mp α)) : f.symm.φ.pullbackForm ξ ∈ p1wiFib (mp β) := by
  rw [p1kh_mem_fib hcov H] at hξ ⊢
  exact hξ.iso f

include H in
theorem p1kh_exists_fib (α : C.Obj) :
    ∃ e : P1khFibre (D := D) hcov α ≃ₗ[ℝ] p1wiFib (mp α),
      ∀ v, P1khRepAt hob hgood hL hcov α v (e v).1 := by
  have hx := p1khR_pt (H (mbH hcov α)) (mbQ hcov α)
  obtain ⟨e, he⟩ := hx.cls.equiv (p1wiFib (mp ((Ψ (mbH hcov α)).obj (mbQ hcov α))))
    (p1wi_mem_of_at (α := mp ((Ψ (mbH hcov α)).obj (mbQ hcov α))) hx.cls)
    fun v w ζ => p1khR_uniq hgood
  obtain ⟨f⟩ := (p1kh_z_iff hob hcov α _).1 (congrArg _ (mbQ_spec hcov α).symm)
  let p : p1wiFib (mp ((Ψ (mbH hcov α)).obj (mbQ hcov α))) ≃ₗ[ℝ] p1wiFib (mp α) :=
    { toFun := fun ξ => ⟨f.symm.symm.φ.pullbackForm ξ.1, p1kh_fib_pull hcov H f.symm ξ.2⟩
      invFun := fun ξ => ⟨f.symm.φ.pullbackForm ξ.1, p1kh_fib_pull hcov H f ξ.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ξ => Subtype.ext (pullbackForm_symm_trans f ξ.1)
      right_inv := fun ξ => Subtype.ext (pullbackForm_symm_trans f.symm ξ.1) }
  refine ⟨e.trans p, fun v => ⟨_, _, f, ?_⟩⟩
  have h1 : f.symm.φ.pullbackForm (f.symm.symm.φ.pullbackForm (e v).1) = (e v).1 :=
    pullbackForm_symm_trans f _
  have h2 : mbVal hcov (TT) _ (mbQ hcov α) ⟨α, v⟩ = v := (TT).T_self _ _ v
  rw [h2]
  exact h1.symm ▸ he v

/-- **The fibre `W_α` as the space of the forms of class `(2, d)` along `α`.** -/
def p1kh_fib (α : C.Obj) : P1khFibre (D := D) hcov α ≃ₗ[ℝ] p1wiFib (mp α) :=
  (p1kh_exists_fib hob hgood hL hcov H α).choose

theorem p1kh_fib_rep (α : C.Obj) (v : P1khFibre (D := D) hcov α) :
    P1khRepAt hob hgood hL hcov α v (p1kh_fib hob hgood hL hcov H α v).1 :=
  (p1kh_exists_fib hob hgood hL hcov H α).choose_spec v

/-- **`v ∈ W_α` represents `ξ` exactly when `ξ` is the form of `v`.** -/
theorem p1kh_rep_iff (α : C.Obj) (v : P1khFibre (D := D) hcov α) (ξ : p1wiFib (mp α)) :
    P1khRepAt hob hgood hL hcov α v ξ.1 ↔ p1kh_fib hob hgood hL hcov H α v = ξ := by
  constructor
  · intro hv
    have h1 := p1kh_fib_rep hob hgood hL hcov H α ((p1kh_fib hob hgood hL hcov H α).symm ξ)
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [hv.unique hob hgood hL hcov h1, LinearEquiv.apply_symm_apply]
  · rintro rfl
    exact p1kh_fib_rep hob hgood hL hcov H α v

/-- **The forms of the fibres are carried by the isomorphisms**: the transition `W_α → W_β` is
`ξ ↦ ξ ∘ Tf⁻¹`. -/
theorem p1kh_fib_iso {α β : C.Obj} (f : (mp α).Iso (mp β)) (v : P1khFibre (D := D) hcov α) :
    (p1kh_fib hob hgood hL hcov H β (p1khTH hob hgood hL hcov α β v)).1 =
      f.symm.φ.pullbackForm (p1kh_fib hob hgood hL hcov H α v).1 := by
  have h1 := (p1kh_fib_rep hob hgood hL hcov H α v).iso hob hgood hL hcov f
  exact congrArg Subtype.val ((p1kh_rep_iff hob hgood hL hcov H β _
    ⟨_, p1kh_fib_pull hcov H f (p1kh_fib hob hgood hL hcov H α v).2⟩).1 h1)

/-- **Two vectors give the same point of `W` exactly when the pairs of their forms are
equivalent.** -/
theorem p1kh_pt_iff (α β : C.Obj) (v : P1khFibre (D := D) hcov α)
    (w : P1khFibre (D := D) hcov β) :
    p1khPt hob hgood hL hcov α v = p1khPt hob hgood hL hcov β w ↔
      (p1khSetoid mp).r ⟨α, p1kh_fib hob hgood hL hcov H α v⟩
        ⟨β, p1kh_fib hob hgood hL hcov H β w⟩ := by
  rw [p1kh_w_iff, p1kh_z_iff hob hcov]
  constructor
  · rintro ⟨⟨f⟩, rfl⟩
    exact ⟨f, (p1kh_fib_iso hob hgood hL hcov H f v).symm⟩
  · rintro ⟨f, hf⟩
    refine ⟨⟨f⟩, (p1kh_fib hob hgood hL hcov H β).injective (Subtype.ext ?_)⟩
    rw [p1kh_fib_iso hob hgood hL hcov H f v]
    exact hf

/-- **The points of `W` are the classes `[α, ξ]`**, `ξ` a form of class `(2, d)` along `α`. -/
def p1khPoints : P1khW hob hgood hL hcov ≃ Quotient (p1khSetoid mp) :=
  Equiv.ofBijective
    (Quotient.lift (fun e : (mbMu hcov (TT)).EObj =>
        (Quotient.mk (p1khSetoid mp) ⟨e.1, p1kh_fib hob hgood hL hcov H e.1 e.2⟩ :
          Quotient (p1khSetoid mp)))
      fun a b hab => Quotient.sound
        ((p1kh_pt_iff hob hgood hL hcov H a.1 b.1 a.2 b.2).1 (Quotient.sound hab)))
    ⟨fun a b => by
      obtain ⟨α, v, rfl⟩ := p1kh_pt_surj hob hgood hL hcov a
      obtain ⟨β, w, rfl⟩ := p1kh_pt_surj hob hgood hL hcov b
      exact fun hab => (p1kh_pt_iff hob hgood hL hcov H α β v w).2 (Quotient.exact hab),
    fun q => by
      induction q using Quotient.inductionOn with | h p => ?_
      refine ⟨p1khPt hob hgood hL hcov p.1 ((p1kh_fib hob hgood hL hcov H p.1).symm p.2),
        congrArg (Quotient.mk _) ?_⟩
      exact Sigma.ext rfl (heq_of_eq ((p1kh_fib hob hgood hL hcov H p.1).apply_symm_apply p.2))⟩

/-- **On the fibre `W_α` the bijection is `v ↦ [α, ξ]`**, `ξ` the form of `v`. -/
theorem p1khPoints_pt (α : C.Obj) (v : P1khFibre (D := D) hcov α) :
    p1khPoints hob hgood hL hcov H (p1khPt hob hgood hL hcov α v) =
      Quotient.mk (p1khSetoid mp) ⟨α, p1kh_fib hob hgood hL hcov H α v⟩ := rfl

/-- **The bijection covers the identity of `Z`.** -/
theorem p1khPoints_proj (z : P1khW hob hgood hL hcov) (α : C.Obj) (ξ : p1wiFib (mp α))
    (hz : p1khPoints hob hgood hL hcov H z = Quotient.mk (p1khSetoid mp) ⟨α, ξ⟩) :
    (mbMu hcov (TT)).proj.orbitMap z = C.toGroupoidStr.π α := by
  obtain ⟨β, v, rfl⟩ := p1kh_pt_surj hob hgood hL hcov z
  obtain ⟨f, -⟩ := Quotient.exact hz
  exact (p1kh_z_iff hob hcov β α).2 ⟨f⟩

/-! ## 4. The section -/

variable (g : ∀ i x, (D i).rep.L x)
  (hg : ∀ i x, p1khR Ψ D mp Rep i x (g i x) ((mp ((Ψ i).obj x)).dbar jStd))

/-- The value of the section at the object `α`. -/
abbrev p1khSec (α : C.Obj) : P1khFibre (D := D) hcov α := g (mbH hcov α) (mbQ hcov α)

include H hg in
/-- **The value of the section at `α` represents `∂̄_J u`** off the nodal points. -/
theorem p1kh_sec_rep (α : C.Obj) : P1khRepAt hob hgood hL hcov α (p1khSec hcov g α)
    (p1wiOff (mp α).dom ((mp α).dbar jStd)) := by
  obtain ⟨f⟩ := (p1kh_z_iff hob hcov α _).1 (congrArg _ (mbQ_spec hcov α).symm)
  refine ⟨_, _, f, ?_⟩
  have h3 : mbVal hcov (TT) _ (mbQ hcov α) ⟨α, p1khSec hcov g α⟩ = g _ (mbQ hcov α) :=
    (TT).T_self _ _ _
  rw [h3, p1wi_off_iso f]
  exact (p1khR_pt (H _) _).nul _ _ (hg _ _)

include H hg in
/-- **The form of the value of the section at `α` is `∂̄_J u`** off the nodal points, `u` the map of
`α`. -/
theorem p1kh_fib_sec (α : C.Obj) :
    (p1kh_fib hob hgood hL hcov H α (p1khSec hcov g α)).1 =
      p1wiOff (mp α).dom ((mp α).dbar jStd) := by
  have h1 : P1WiDb (mp α) := by
    obtain ⟨i, x, rfl⟩ := hcov α
    exact (p1khR_pt (H i) x).db
  exact congrArg Subtype.val ((p1kh_rep_iff hob hgood hL hcov H α _
    ⟨_, (p1kh_mem_fib hcov H α _).2 h1⟩).1 (p1kh_sec_rep hob hgood hL hcov H g hg α))

end Glue

end GWMemoir
