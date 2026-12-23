import GWMemoir.P1Kh3
import GWMemoir.P1Kf2

/-!
# The bundle `W → Z` over a family of charts is the bundle of the `(0,1)`-forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2–1.3 (pp. 7–8) and
Theorem 1.10, for a family of charts with bundle data (`GWMemoir.P1hmZH`) and the strong bundle
`W → Z` over a locally finite shrinking `T` of it (`GWMemoir.p1hmZW`).

* `p1khN_cls`, `p1khT_cls`, `p1khC_cls`, `p1khSm_cls`: the bundles over the charts at twisted
  centres of the types `N`, `T`, `C` and over the charts at smooth centres satisfy `P1khCls`: their
  fibres are the spaces of the `(0,1)`-forms of class `(2, δ₀)`;
* **`p1khBd_cls`**: so do the bundle data `p1keBd` of the family of all stable maps of the class;
* `p1khV h T α`: the fibre `W_α`; `p1khMu`: the transitions `W_α → W_β`; `p1khDbar`: the value of
  the section; `P1khTot h T`: the points of `W`;
* `P1khMemoir h T`: the description of `W`: the points are the classes `[α, ξ]`, linearly on the
  fibres and over the identity of `Z`; the isomorphisms of stable maps act by the pull-back of forms;
  the section is `[α, ∂̄_J α]`;
* **`p1kh_memoir`**: this holds for every family with `P1khCls`;
* `p1kh_witness`: there is a family which satisfies `P1hmZH` and `P1khCls`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The charts -/

lemma p1kh_nul_iff {m : ℕ} {X : NodalSurface m} {L M : Type*} {Rep : L → Form E2 X → Prop}
    {Rep' : M → Form E2 X → Prop} (h : P1WiNul X Rep) (e : M → L)
    (he : ∀ v ζ, Rep' v ζ ↔ Rep (e v) ζ) : P1WiNul X Rep' := fun _ _ hv =>
  (he _ _).2 (h _ _ ((he _ _).1 hv))

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (hO : P1hfOK hA δ h0 hmono hD D) (h1 : ∀ j, A.s0 j = 1)
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub : p1hfOb hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO ⊆ ⋃ i, Ob i)

/-- **The charts of type `N`.** -/
theorem p1khN_cls : P1khCls (p1htBd (haut := haut) F hO h1 hsub).toB := fun x =>
  { cls := p1htBd_class F hO h1 hsub x
    nul := p1kh_nul_iff (p1kh_N_nul F hO (ULift.down x)) _ (p1ht_hpRep_iff F hO h1 hsub x)
    db := P1WiDb.of_comps h0 (α := p1hfObj hO (ULift.down x)) (p1kh_N_sph hO (ULift.down x)) }

end N

section T

variable {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D)
  (hle : P1NBLe C) (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hgOb C hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

/-- **The charts of type `T`.** -/
theorem p1khT_cls : P1khCls (p1hyBd F hle hE h1 h haut hs).toB := fun x =>
  { cls := p1hyBd_class F hle hE h h1 haut hs x
    nul := p1kh_nul_iff (p1kh_T_nul F hle hE h (ULift.down x)) _
      (p1keT_rep_iff F hle hE h1 h haut hs x)
    db := P1WiDb.of_comps C.h0 (α := p1hyOb hle hE h (ULift.down x))
      (p1kh_T_sph hle hE h (ULift.down x)) }

end T

section C

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} (F : P1hzFit C D.r) (h : P1hhOK C D)
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hhOb C isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

/-- **The charts of type `C`.** -/
theorem p1khC_cls : P1khCls (p1hzBd F h haut hs).toB := fun x =>
  { cls := p1hzBd_class F h haut hs x
    nul := p1kh_nul_iff (p1kh_C_nul F h (ULift.down x)) _ (p1hz_hpRep_iff F h haut hs x)
    db := P1WiDb.of_comps C.h0 (α := p1hhObj h (ULift.down x)) (p1kh_C_sph h (ULift.down x)) }

end C

section Sm

variable (K : P1hsCen) {R : ℝ} {d : ℝ} (hR : 0 < R) {ι : Type}
  {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hs : p1hsOb K R d ⊆ ⋃ i, Ob i)

/-- **The charts at smooth centres.** -/
theorem p1khSm_cls (hd : 0 ≤ d) : P1khCls (p1keSmBd (haut := haut) K hR hs).toB := fun x =>
  { cls := p1keSmBd_class K hR hs hd x
    nul := p1wi_nul_smooth (X := (p1hsStable K d (ULift.down x).1).dom)
      (fun y => p1kh_no_nodal (X := (p1hsStable K d (ULift.down x).1).dom) rfl y) _
    db := P1WiDb.of_comps hd (α := p1hsStable K d (ULift.down x).1) p1kh_sph_sphere }

end Sm

/-- **The fibres of the bundle data of the family of all stable maps of the class are the spaces of
the `(0,1)`-forms of class `(2, δ₀)`**, at every point of every chart. -/
theorem p1khBd_cls {B : P1hiBase} {Q : P1hiExt B} : ∀ i : P1hiIdx B Q, P1khCls (p1keBd i).toB
  | .sm u _ hR => p1khSm_cls (haut := p1hmZ_haut) (p1hiCen u) hR _ p1mob8CT.hδ0.le
  | .N _ h hc _ => p1khN_cls (haut := p1hmZ_haut) hc.fit h B.N_h1 (p1hi_sub_N B h)
  | .T _ h hc _ => p1khT_cls hc.fit B.T_hle B.T_hE B.T_h1 h p1hmZ_haut (p1hi_sub_T B h)
  | .C _ h _ hc _ => p1khC_cls hc.fit h p1hmZ_haut (p1hi_sub_C B h)

/-! ## 2. The bundle over the shrunk charts -/

section Bundle

variable {d : ℝ} {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
  (h : P1hmZH Φ A n) (T : P1hmShr Φ)

/-- The objects of `Z`: the stable maps of the shrunk charts. -/
abbrev P1khObj : Type 1 := (t4gCat (p1hmObR (T.fam h.hG)) (p1hmObR_haut (T.fam h.hG))).Obj

/-- The stable map of an object. -/
abbrev p1khMp (α : P1khObj h T) : StableMap omS2 3 3 d := α.1

/-- The point of `Z` given by an object. -/
abbrev p1khZPt (α : P1khObj h T) :
    (t4gCat (p1hmObR (T.fam h.hG)) (p1hmObR_haut (T.fam h.hG))).OrbitSpace :=
  (t4gCat (p1hmObR (T.fam h.hG)) (p1hmObR_haut (T.fam h.hG))).π α

/-- The charts of `Z` as local uniformizers. -/
abbrev p1khLU (i : T.Idx) := p1hmLU (p1hmZ_ne h T) (p1hmEP_hB _) (p1hmZ_313 h T)
  (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _) (p1hmZ_16 h T _) i

/-- The pairs `(α, ξ)`, `ξ ∈ S(α)`, up to equivalence. -/
abbrev P1khCl : Type 1 := Quotient (p1khSetoid (C := p1hmGCT (p1hmEP_hB _) (p1hmZ_313 h T)
  (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _) (p1hmZ_16 h T _)) (p1khMp h T))

/-- **The class `[α, ξ]`** of a stable map `α` and a form `ξ` of class `(2, d)` along `α`. -/
def p1khMk (α : P1khObj h T) (ξ : p1wiFib α.1) : P1khCl h T := Quotient.mk _ ⟨α, ξ⟩

/-- **`[α, ξ] = [β, ζ]` exactly when `ζ ∘ Tf = ξ` for an isomorphism `f : α ≅ β`**, that is
`ζ = ξ ∘ Tf⁻¹`. -/
theorem p1khMk_iff (α β : P1khObj h T) (ξ : p1wiFib α.1) (ζ : p1wiFib β.1) :
    p1khMk h T α ξ = p1khMk h T β ζ ↔
      ∃ f : α.1.Iso β.1, f.symm.φ.pullbackForm ξ.1 = ζ.1 := Quotient.eq

/-- The bundle transitions of `W → Z`. -/
abbrev p1khGl := P1hmGl (p1hmZ_ne h T) (p1hmEP_hB _) (p1hmZ_313 h T)
  (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _) (p1hmZ_16 h T _) (p1hmZA_ok h T)
  (p1hmZA_loc h T)

theorem p1kh_hcov (α : (p1hmGCT (p1hmEP_hB _) (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG))
    (p1hmZ_322 h T _) (p1hmZ_16 h T _)).Obj) : ∃ i x, (p1khLU h T i).obj x = α :=
  p1hmLU_hcov (p1hmEP_obj (T.fam h.hG)) (p1hmZ_ne h T) (p1hmEP_hB _)
    (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _) (p1hmZ_16 h T _) α

theorem p1kh_hob (i x j y) : MBRel (p1khLU h T) i x j y ↔ Nonempty
    (((p1khLU h T i).obj x).1.Iso ((p1khLU h T j).obj y).1) :=
  p1hmLU_rel (p1hmZ_ne h T) (p1hmEP_hB _)
    (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _) (p1hmZ_16 h T _) i x j y

/-- The fibre representation of `W → Z`. -/
abbrev p1khFR (k' : ℕ) (δ' : ℝ) := p1hmFibRep (p1hmEP_obj (T.fam h.hG)) (T.hG' h.hG)
  (p1hmZ_ne h T) (p1hmEP_hB _) (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _)
  (p1hmZ_16 h T _) (p1hmZA_ok h T) (p1hmZA_loc h T) k' δ'

/-- **The fibre `W_α`** of the bundle `W → Z` over the object `α`. -/
abbrev p1khV (α : P1khObj h T) : Type 1 :=
  P1khFibre (Ψ := p1khLU h T) (D := fun i => (p1hmZA h T i).D) (p1kh_hcov h T) α

/-- **The transition `W_α → W_β`** of the functor `W`. -/
abbrev p1khMu (α β : P1khObj h T) : p1khV h T α →L[ℝ] p1khV h T β :=
  mbTH (p1kh_hcov h T) (p1khGl h T) α β

/-- **The points of `W`**: the space of the bundle `p1hmZW h T`. -/
abbrev P1khTot : Type 1 := (mbMu (p1kh_hcov h T) (p1khGl h T)).groupoid.OrbitSpace

/-- The point of `W` given by `v ∈ W_α`. -/
abbrev p1khTotPt (α : P1khObj h T) (v : p1khV h T α) : P1khTot h T :=
  (mbMu (p1kh_hcov h T) (p1khGl h T)).groupoid.π ⟨α, v⟩

/-- The projection `W → Z`. -/
abbrev p1khProj : P1khTot h T → (t4gCat (p1hmObR (T.fam h.hG))
    (p1hmObR_haut (T.fam h.hG))).OrbitSpace :=
  (mbMu (p1kh_hcov h T) (p1khGl h T)).proj.orbitMap

/-- **The strong bundle `W → Z`** of the family, `p1hmZW h T`, is a strong bundle structure on this
projection. -/
theorem p1kh_total : ∃ (t : TopologicalSpace (P1khTot h T)) (t' : TopologicalSpace
    (t4gCat (p1hmObR (T.fam h.hG)) (p1hmObR_haut (T.fam h.hG))).OrbitSpace)
    (W : @StrongPolyfoldBundle (P1khTot h T) _ t t' (p1khProj h T)), HEq W (p1hmZW h T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 2
  · exact p1hmZW h T
  · exact HEq.rfl

/-- **The value of the section `∂̄_J`** (`p1hmZDbar h T k' δ'`) at the object `α`. -/
abbrev p1khDbar (k' : ℕ) (δ' : ℝ) (α : P1khObj h T) : p1khV h T α :=
  (p1khFR h T k' δ').dbar (mbFibRep_dbarInDom _ _ _ _ _ _ _ _ _ _ _ _) α

/-- **The vector `v ∈ W_α` represents the form `ξ`** along `α`: in a chart `(i, x)` with an
isomorphism `f : α ≅ Ψ_i(x)`, the vector over `x` which corresponds to `v` represents `ξ ∘ Tf⁻¹`. -/
def P1khRepr (α : P1khObj h T) (v : p1khV h T α) (ξ : Form E2 α.1.dom) : Prop :=
  P1khRepAt (Ψ := p1khLU h T) (D := fun i => (p1hmZA h T i).D) (mp := fun α => α.1)
    (Rep := fun i => (p1hmZA h T i).Rep) (p1kh_hob h T) (fun i => (p1hmZA_ok h T i).good)
    (p1hmZA_loc h T) (p1kh_hcov h T) α v ξ

/-- **`W → Z` is the bundle of the `(0,1)`-forms of class `(2, d)`** (memoir §1.2–1.3).  Let `S(α)`
be the space of these forms along the object `α` (`p1wiFib`).  There are linear isomorphisms
`φ_α : W_α ≃ S(α)`, `φ_α(v) = ξ` if `v` represents `ξ`, and a bijection of the points of `W` with
the classes `[α, ξ]`, `ξ ∈ S(α)`, where `(α, ξ) ~ (β, ζ)` if `ζ ∘ Tf = ξ` for an isomorphism
`f : α ≅ β`, such that

* the transition `W_α → W_β` along an isomorphism `f` is the pull-back `ξ ↦ ξ ∘ Tf⁻¹`;
* the bijection is `v ↦ [α, φ_α(v)]` on `W_α` and covers the identity of `Z`;
* the value of the section at `α` is the form `∂̄_J u` along the map `u` of `α` off the nodal
  points. -/
def P1khMemoir (k' : ℕ) (δ' : ℝ) : Prop :=
  (∀ (α : P1khObj h T) (ζ : Form E2 α.1.dom), ζ ∈ p1wiFib α.1 ↔
    P1WiClass α.1.dom α.1.u d ζ) ∧
  ∃ (φ : ∀ α : P1khObj h T, p1khV h T α ≃ₗ[ℝ] p1wiFib α.1)
    (Θ : P1khTot h T ≃ P1khCl h T),
    (∀ α v ζ, P1khRepr h T α v ζ.1 ↔ φ α v = ζ) ∧
    (∀ α β (f : α.1.Iso β.1) v,
      (φ β (p1khMu h T α β v)).1 = f.symm.φ.pullbackForm (φ α v).1) ∧
    (∀ α v, Θ (p1khTotPt h T α v) = p1khMk h T α (φ α v)) ∧
    (∀ (z : P1khTot h T) (α : P1khObj h T) (ξ : p1wiFib α.1), Θ z = p1khMk h T α ξ →
      p1khProj h T z = p1khZPt h T α) ∧
    (∀ α, (φ α (p1khDbar h T k' δ' α)).1 = p1wiOff α.1.dom (α.1.dbar jStd))

/-- The conditions pass to the shrunk charts. -/
theorem p1kh_cls_shr (H : ∀ i, P1khCls (A i).toB) (i : T.Idx) : P1khCls (p1hmZA h T i).toB :=
  (H i.1).br (h.ok i.1).good (T.V i.1) (T.isOpen i.1)

/-- The section of the bundle data represents `∂̄_J u`. -/
lemma p1kh_sec_repr {Ψ : (t4gCat Ob haut).Uniformizer} {A : P1hmBd Ψ} {m : ℤ} (hA : A.Ok m)
    (x : Ψ.O) : P1hpRep A.toB x ((A.D.fiber x).symm (A.g x)) ((A.toB.ob x).dbar jStd) := by
  intro f
  have e : f.symm.φ.pullbackForm ((A.toB.ob x).dbar jStd) =
      (A.toB.ob (A.toB.p ((A.D.fiber x).symm (A.g x)))).dbar jStd := f.symm.pullbackForm_dbar jStd
  rw [e]
  exact hA.rep x

/-- **`W → Z` is the bundle of the `(0,1)`-forms of class `(2, d)`**, for every family of charts
whose bundle data satisfy `P1khCls`, and every locally finite shrinking of it. -/
theorem p1kh_memoir (H : ∀ i, P1khCls (A i).toB) (T : P1hmShr Φ) (k' : ℕ) (δ' : ℝ) :
    P1khMemoir h T k' δ' := by
  have hg := fun i => (p1hmZA_ok h T i).good
  have HS : ∀ i, P1khCls (p1zbU (p1khLU h T) (fun i => (p1hmZA h T i).D)
      (p1khOb (p1khLU h T) fun α => α.1) (fun i => (p1hmZA h T i).Rep) i) := p1kh_cls_shr h T H
  have hs : ∀ i x, p1khR (p1khLU h T) (fun i => (p1hmZA h T i).D) (fun α => α.1)
      (fun i => (p1hmZA h T i).Rep) i x ((p1hmZA h T i).g x)
      (((p1khLU h T i).obj x).1.dbar jStd) := fun i x => p1kh_sec_repr (p1hmZA_ok h T i) x
  refine ⟨p1kh_mem_fib (p1kh_hcov h T) HS,
    p1kh_fib (p1kh_hob h T) hg (p1hmZA_loc h T) (p1kh_hcov h T) HS,
    p1khPoints (p1kh_hob h T) hg (p1hmZA_loc h T) (p1kh_hcov h T) HS,
    p1kh_rep_iff (p1kh_hob h T) hg (p1hmZA_loc h T) (p1kh_hcov h T) HS,
    fun α β f v => p1kh_fib_iso (p1kh_hob h T) hg (p1hmZA_loc h T) (p1kh_hcov h T) HS f v,
    fun α v => p1khPoints_pt (p1kh_hob h T) hg (p1hmZA_loc h T) (p1kh_hcov h T) HS α v,
    fun z α ξ hz => p1khPoints_proj (p1kh_hob h T) hg (p1hmZA_loc h T) (p1kh_hcov h T) HS z α ξ hz,
    fun α => ?_⟩
  have e : p1khDbar h T k' δ' α = p1khSec (p1kh_hcov h T) (fun i => (p1hmZA h T i).g) α :=
    lineFibreRepW_dbar _ _ _ _ _ _ _ _ _ α
  rw [e]
  exact p1kh_fib_sec (p1kh_hob h T) hg (p1hmZA_loc h T) (p1kh_hcov h T) HS _ hs α

end Bundle

/-! ## 3. The conditions hold together -/

/-- The conditions for the data of a model. -/
def P1khDatCls (e : P1zbDat) : Prop :=
  ∀ i (x : (p1gbΨ e.D e.In e.h322 i).O), P1khPt (p1bz7Ob e.D i x)
    ((p1byReal e.CF e.In e.h322 e.hrN e.hrT e.hrC).Rep i x)

theorem p1kh_dat_cls (M : P1fbModel) (hH : P1bvgHemi M.F.D) : P1khDatCls M.dat := fun i x =>
  { cls := p1wi_at_all M.tr hH i x
    nul := p1wi_nul_all M.tr hH i x
    db := p1wi_db_all M.tr hH i x }

/-- The bundle charts of a small family satisfy `P1khCls` if its data do. -/
theorem p1khW_cls {X : P1zbFam} {H : P1zbIn X} (τ : P1zbTr X H) (h : P1khDatCls τ.dat) (i) :
    P1khCls (p1zbW X H i) := fun x => by
  let _ := (p1gbAllB (p1zbNd X H) i).addK x
  let _ := (p1gbAllB (p1zbNd X H) i).modK x
  refine (h i x).of_equiv ((p1gbAllB (p1zbNd X H) i).fiber x).toLinearEquiv ?_
  rintro ⟨k, rfl⟩ ζ
  have hs : ∀ f : ((p1zbW X H i).ob ((p1zbW X H i).p k)).Iso ((p1zbW X H i).ob
      ((p1zbW X H i).p k)), f.symm.φ.pullbackForm ζ = ζ := fun f => by
    obtain rfl := p1g2_haut X.F _ (p1g2Psi X.F i |>.obj _).2 f
    exact p1hp_refl_pull ζ
  exact ⟨fun hv => (hs (.refl _)) ▸ hv (.refl _), fun hv f => (hs f).symm ▸ hv⟩

/-- **There is a family with bundle data which satisfies `P1hmZH` and `P1khCls`**, so that
`p1kh_memoir` applies to it, with a locally finite shrinking. -/
theorem p1kh_witness : ∃ (X : P1zbFam)
    (A : ∀ i, P1hmBd (p1zfUPsi X.toP1zfPack X.toP1zfPack i))
    (h : P1hmZH (p1zfUPsi X.toP1zfPack X.toP1zfPack) A (6 : ℕ)),
    (∀ i, P1khCls (A i).toB) ∧ Nonempty (P1hmShr (p1zfUPsi X.toP1zfPack X.toP1zfPack)) ∧
      ∀ T k' δ', P1khMemoir h T k' δ' := by
  obtain ⟨σ, ρ, S⟩ := p1zb_exists_sys
  obtain ⟨σ', h⟩ := p1zb_dat_of_model σ
  obtain ⟨M, hM, -, hw, hH⟩ := p1wi_exists_model_of p1bvg_small_hemi σ'
  obtain ⟨X, hX, HX, τ, e, -⟩ := h M hM hw
  have k := p1hmU_witness S hX hX HX HX
  have hc : ∀ i, P1khCls (p1zbW X HX i) := p1khW_cls τ (e.symm ▸ p1kh_dat_cls M hH)
  have hA : ∀ i, P1khCls (p1hmUA S hX hX HX HX i).toB
    | .inl i => hc i
    | .inr i => hc i
  exact ⟨X, _, k, hA, k.exists_shr, p1kh_memoir k hA⟩

end GWMemoir
