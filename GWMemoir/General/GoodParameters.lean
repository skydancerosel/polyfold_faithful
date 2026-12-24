import GWMemoir.General.GoodData
import GWMemoir.General.StrongSplicing

/-!
# The parameters `(a, v, η)` of the good uniformizing family (Memoir (3.1), Definition 3.11)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, pp. 66–69.

Let `D` be good data centred at the stable map `α = (S, j, M, D, u)`, `G` the automorphism group of
`α`.  The set (3.1) is
`O = {(a, v, η) | (a, v) ∈ O, η ∈ U, η(z) ∈ H_{u(z)} for z ∈ Σ, π_a η = η}`.

* `GoodData.constr`: the linear constraints `η(z) ∈ H_{u(z)}`, `z ∈ Σ`; `GoodData.Eu`: the sc-Banach
  space `E_u`; `GoodData.sec`: the section along `u` of an element.
* **`GoodData.params`**: the set `O` of (3.1), as an open subset of the splicing core of `E_u`
  (`HolAtlas.coreSet`); **`GoodData.mem_params_iff`**: its description by sections;
  `GoodData.exists_mem_params`: every triple of (3.1) occurs; `GoodData.zero_mem_params`.
* `GoodData.actE`: the sc-isomorphism `η ↦ η ∘ g⁻¹` of `E_u`; **`GoodData.act`**: the action
  `g ∗ (a, v, η) = (g ∗ (a, v), η ∘ g⁻¹)`; **`GoodData.act_mem_params`**: `O` is invariant;
  `GoodData.act_one`, `GoodData.act_mul`; `GoodData.instMulActionParams`; `GoodData.actOp`,
  `GoodData.isScSmooth_act`: the action is linear and sc-smooth.

The condition `|a| < r` in `O`, with the number `r = neckRadius σ ≤ 1/2` of the splicing, ensures that
the middle parts of the necks meet neither `Σ` nor the other discs of the atlas.  The memoir obtains
this by the choice of `O`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable (D : GoodData α)

/-! ## 1. The space `E_u` -/

/-- The finite set `Σ`. -/
def stabFinset : Finset α.dom.S := D.stab.finite.toFinset

/-- **The constraints `η(z) ∈ H_{u(z)} = T_{u(z)} M_{u(z)}`, `z ∈ Σ`.** -/
def constr : LinearConstraints α.dom E where
  ns := D.stabFinset.card
  pt i := (D.stabFinset.equivFin.symm i).1
  H i := D.T.tangent (α.u (D.stabFinset.equivFin.symm i).1) (α.u (D.stabFinset.equivFin.symm i).1)

lemma constr_pt_mem (i : Fin D.constr.ns) : D.constr.pt i ∈ D.stabSet :=
  D.stab.finite.mem_toFinset.1 (D.stabFinset.equivFin.symm i).2

lemma constr_H (i : Fin D.constr.ns) :
    D.constr.H i = D.T.tangent (α.u (D.constr.pt i)) (α.u (D.constr.pt i)) := rfl

lemma exists_constr_pt {z : α.dom.S} (hz : z ∈ D.stabSet) : ∃ i, D.constr.pt i = z :=
  ⟨D.stabFinset.equivFin ⟨z, D.stab.finite.mem_toFinset.2 hz⟩, by
    change (D.stabFinset.equivFin.symm (D.stabFinset.equivFin _)).1 = z
    rw [Equiv.symm_apply_apply]⟩

lemma constr_iff (η : Section E α.dom) : (∀ i, (η (D.constr.pt i) : E) ∈ D.constr.H i) ↔
    ∀ z ∈ D.stabSet, (η z : E) ∈ D.T.tangent (α.u z) (α.u z) := by
  refine ⟨fun h z hz => ?_, fun h i => h _ (D.constr_pt_mem i)⟩
  obtain ⟨i, rfl⟩ := D.exists_constr_pt hz
  exact h i

/-- The smooth points of `E_u` are dense. -/
lemma constr_dense : D.A.ConstraintsDense δ D.centre.pos.le D.centre.mono D.constr :=
  HolAtlas.constraintsDense D.constr
    (HolAtlas.sectionsDense D.centre.sep D.centre.regular D.centre.lt D.centre.pos.le D.centre.mono)
    α.continuous

/-- **The sc-Banach space `E_u`.** -/
def Eu : ScBanach := D.A.constraintSc δ D.centre.pos.le D.centre.mono D.constr D.constr_dense

/-- The inclusion `E_u ⊆ H^{3,δ₀}_c(S, u^*TQ)`. -/
def incE : D.Eu 0 →L[ℝ] D.centre.sections 0 :=
  (ContinuousLinearMap.codRestrict
    (Submodule.subtypeL (D.A.constraintSpace δ D.centre.pos.le D.centre.mono D.constr))
    (D.A.sectionSpace δ D.centre.pos.le D.centre.mono)
    fun w => D.A.constraintSpace_le δ D.centre.pos.le D.centre.mono D.constr w.2)

lemma incE_val (w : D.Eu 0) : (D.incE w).1 = w.1 := rfl

lemma incE_injective : Injective D.incE := fun _ _ h => Subtype.ext (congrArg (fun x => x.1) h)

/-- **The section along `u` of an element of `E_u`.** -/
def sec (w : D.Eu 0) : Section E α.dom := D.centre.sec (D.incE w)

lemma sec_injective : Injective D.sec := D.centre.sec_injective.comp D.incE_injective

lemma isContSection_sec (w : D.Eu 0) : IsContSection α.u (D.sec w) := D.centre.isContSection_sec _

lemma isMatching_sec (w : D.Eu 0) : IsMatchingSection α.dom (D.sec w) := D.centre.isMatching_sec _

lemma isRep_sec (w : D.Eu 0) : HolAtlas.IsRep (A := D.A) (h0 := D.centre.pos.le)
    (hmono := D.centre.mono) (D.sec w) w.1 := D.centre.isRep_sec _

/-- `η(z) ∈ H_{u(z)}` for `z ∈ Σ`. -/
theorem sec_mem_tangent (w : D.Eu 0) {z : α.dom.S} (hz : z ∈ D.stabSet) :
    (D.sec w z : E) ∈ D.T.tangent (α.u z) (α.u z) := by
  obtain ⟨η, h1, -, h3, h4⟩ := (HolAtlas.mem_constraintSpace α.continuous D.constr).1 w.2
  have : η = D.sec w := HolAtlas.IsRep.section_unique α.continuous h1 (D.isContSection_sec w) h3
    (D.isRep_sec w)
  exact this ▸ (D.constr_iff η).1 h4 z hz

/-- Every section of class `(3, δ₀)` with equal values at the nodal pairs and `η(z) ∈ H_{u(z)}` for
`z ∈ Σ` belongs to `E_u`. -/
theorem exists_sec_eq {v : D.centre.sections 0}
    (h : ∀ z ∈ D.stabSet, (D.centre.sec v z : E) ∈ D.T.tangent (α.u z) (α.u z)) :
    ∃ w : D.Eu 0, D.incE w = v :=
  ⟨⟨v.1, (HolAtlas.mem_constraintSpace α.continuous D.constr).2 ⟨D.centre.sec v,
    D.centre.isContSection_sec v, D.centre.isMatching_sec v, D.centre.isRep_sec v,
    (D.constr_iff _).2 h⟩⟩, rfl⟩

/-! ## 2. The set `O` -/

/-- The space of the parameters `v`. -/
abbrev Vsp : ScBanach := ScBanach.const D.family.𝔡.E

/-- **The space `N ⊕ (E ⊕ E_u)` of the triples `(a, (v, η))`.** -/
abbrev ParSp : ScBanach := parDom (α.dom.nodes → ℂ) (D.Vsp.prod D.Eu)

/-- The parameter `(a, v)` of the family of surfaces. -/
def surfPar (p : D.ParSp 0) : D.family.Param := (p.1, p.2.1)

/-- The section `η`. -/
def secOf (p : D.ParSp 0) : Section E α.dom := D.sec p.2.2

/-- The open set `{(a, v, η) | (a, v) ∈ O, η ∈ U}`. -/
def parOpen : Set (D.ParSp 0) := {p | D.surfPar p ∈ D.family.O ∧ D.incE p.2.2 ∈ D.U}

lemma continuous_surfPar : Continuous D.surfPar :=
  continuous_fst.prodMk (continuous_fst.comp continuous_snd)

lemma isOpen_parOpen : IsOpen D.parOpen :=
  (D.family.isOpen_O.preimage D.continuous_surfPar).inter
    (D.isOpen_U.preimage (D.incE.continuous.comp (continuous_snd.comp continuous_snd)))

variable (o : NodeOrder α.dom) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **Memoir (3.1): the set `O`** of the triples `(a, v, η)`, an open subset of the splicing core.  The
order `o` of the nodal pairs plays no role (`mem_params_iff`). -/
def params : Set (D.ParSp 0) :=
  HolAtlas.coreSet o hβ D.centre.pos α.continuous α.matching D.constr_dense D.deep D.constr_pt_mem
    D.Vsp D.parOpen

/-- **`O = {(a, v, η) | (a, v) ∈ O, η ∈ U, π_a η = η}`**, with `|a| < r`. -/
theorem mem_params_iff {p : D.ParSp 0} : p ∈ D.params o hβ ↔
    D.surfPar p ∈ D.family.O ∧ ‖(p.1 : α.dom.nodes → ℂ)‖ < HolAtlas.neckRadius D.σ ∧
      D.incE p.2.2 ∈ D.U ∧ HolAtlas.projSec D.A β p.1 (D.secOf p) = D.secOf p := by
  have key : ‖(p.1 : α.dom.nodes → ℂ)‖ < HolAtlas.neckRadius D.σ →
      (D.A.splicingProj δ D.centre.pos.le D.centre.mono o hβ D.centre.pos p.1 p.2.2.1 = p.2.2.1 ↔
        HolAtlas.projSec D.A β p.1 (D.secOf p) = D.secOf p) := fun ha => by
    have hs := HolAtlas.smallFor_of_lt ha
    have h1 := HolAtlas.isRep_projSec D.deep hs hβ (o := o) (hδ := D.centre.pos) α.continuous
      α.matching (D.isContSection_sec p.2.2) (D.isMatching_sec p.2.2) (D.isRep_sec p.2.2)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at h1
      exact HolAtlas.IsRep.section_unique α.continuous (HolAtlas.isContSection_projSec D.deep hs hβ
        α.continuous (D.isContSection_sec p.2.2)) (D.isContSection_sec p.2.2) h1 (D.isRep_sec p.2.2)
    · have h' : HolAtlas.projSec D.A β p.1 (D.sec p.2.2) = D.sec p.2.2 := h
      rw [h'] at h1
      exact h1.unique (D.isRep_sec p.2.2)
  have h := HolAtlas.mem_coreSet_iff (o := o) (hβ := hβ) (hδ := D.centre.pos) α.continuous
    α.matching D.constr_dense D.deep D.constr_pt_mem (V := D.Vsp) (U := D.parOpen) (p := p)
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3, h1, h4, (key h1).1 h2⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, (key h2).2 h4⟩, h1, h3⟩

/-- The same for a triple. -/
theorem mem_params_mk {a : α.dom.nodes → ℂ} {v : D.family.𝔡.E} {w : D.Eu 0} :
    ((a, (v, w)) : D.ParSp 0) ∈ D.params o hβ ↔ ((a, v) : D.family.Param) ∈ D.family.O ∧
      ‖a‖ < HolAtlas.neckRadius D.σ ∧ D.incE w ∈ D.U ∧
        HolAtlas.projSec D.A β a (D.sec w) = D.sec w := D.mem_params_iff o hβ

/-- Every triple as in (3.1) is an element of `O`. -/
theorem exists_mem_params {b : D.family.Param} (hb : b ∈ D.family.O)
    (hr : ‖(b.1 : α.dom.nodes → ℂ)‖ < HolAtlas.neckRadius D.σ) {v : D.centre.sections 0} (hv : v ∈ D.U)
    (hH : ∀ z ∈ D.stabSet, (D.centre.sec v z : E) ∈ D.T.tangent (α.u z) (α.u z))
    (hπ : HolAtlas.projSec D.A β b.1 (D.centre.sec v) = D.centre.sec v) :
    ∃ p ∈ D.params o hβ, D.surfPar p = b ∧ D.secOf p = D.centre.sec v := by
  obtain ⟨w, rfl⟩ := D.exists_sec_eq hH
  exact ⟨(b.1, (b.2, w)), (D.mem_params_iff o hβ).2 ⟨hb, hr, hv, hπ⟩, rfl, rfl⟩

/-- `(0, 0, 0) ∈ O`. -/
theorem zero_mem_params : (0 : D.ParSp 0) ∈ D.params o hβ := by
  have h0 : D.incE (0 : D.Eu 0) = 0 := map_zero _
  have h1 : D.secOf 0 = 0 := by
    change D.centre.sec (D.incE 0) = 0; rw [h0, map_zero]
  refine (D.mem_params_iff o hβ).2 ⟨D.family.zero_mem, ?_, ?_, ?_⟩
  · change ‖(0 : α.dom.nodes → ℂ)‖ < _
    rw [norm_zero]; exact HolAtlas.neckRadius_pos _
  · change D.incE 0 ∈ D.U; rw [h0]; exact D.zero_mem_U
  · rw [h1]
    have hs : HolAtlas.SmallFor D.σ (0 : α.dom.nodes → ℂ) :=
      HolAtlas.smallFor_of_lt (by rw [norm_zero]; exact HolAtlas.neckRadius_pos _)
    have h := HolAtlas.projSec_smul (β := β) D.deep hs 0 (0 : Section E α.dom)
    rwa [zero_smul, zero_smul] at h

/-- `(a, v, η)` is determined by `(a, v)` and the section. -/
lemma ext_par {p q : D.ParSp 0} (h : D.surfPar p = D.surfPar q) (h' : D.secOf p = D.secOf q) :
    p = q :=
  Prod.ext (congrArg (fun b : D.family.Param => b.1) h)
    (Prod.ext (congrArg (fun b : D.family.Param => b.2) h) (D.sec_injective h'))

/-! ## 3. The action of `G` -/

variable (g : StableMap.Iso α α)

lemma constr_invariant (l' : Fin D.constr.ns) :
    ∃ l, g.φ.φ (D.constr.pt l) = D.constr.pt l' ∧ D.constr.H l = D.constr.H l' := by
  have h : D.constr.pt l' ∈ g.φ.φ '' D.stabSet := by
    rw [D.stab.invariant g]; exact D.constr_pt_mem l'
  obtain ⟨z, hz, hz'⟩ := h
  obtain ⟨l, rfl⟩ := D.exists_constr_pt hz
  exact ⟨l, hz', by rw [constr_H, constr_H, ← hz', g.comm]⟩

lemma constr_invariant' (l : Fin D.constr.ns) :
    ∃ l', g.φ.φ (D.constr.pt l) = D.constr.pt l' ∧ D.constr.H l' = D.constr.H l := by
  obtain ⟨l', hl'⟩ := D.exists_constr_pt (D.stab.apply_mem g (D.constr_pt_mem l))
  exact ⟨l', hl'.symm, by rw [constr_H, constr_H, hl', g.comm]⟩

lemma exists_actE : ∃ S : ScIso D.Eu D.Eu, ∀ w, D.incE (S 0 w) = D.centre.act g 0 (D.incE w) := by
  obtain ⟨S, hS⟩ := HolAtlas.exists_constraintIso D.centre.sep D.centre.sep D.centre.regular
    D.centre.regular
    (HolAtlas.sectionsDense D.centre.sep D.centre.regular D.centre.lt D.centre.pos.le D.centre.mono)
    (HolAtlas.sectionsDense D.centre.sep D.centre.regular D.centre.lt D.centre.pos.le D.centre.mono)
    g.φ g.comm (C := D.constr) (C' := D.constr)
    (fun l' => let ⟨l, h, h'⟩ := D.constr_invariant g l'; ⟨l, h, h'.le⟩)
    (fun l => let ⟨l', h, h'⟩ := D.constr_invariant' g l; ⟨l', h, h'.le⟩)
  exact ⟨S, fun w => Subtype.ext (hS 0 w)⟩

/-- **The sc-isomorphism `η ↦ η ∘ g⁻¹` of `E_u`.** -/
def actE : ScIso D.Eu D.Eu := (D.exists_actE g).choose

lemma incE_actE (w : D.Eu 0) : D.incE (D.actE g 0 w) = D.centre.act g 0 (D.incE w) :=
  (D.exists_actE g).choose_spec w

lemma sec_actE (w : D.Eu 0) : D.sec (D.actE g 0 w) = pushSec g.φ (D.sec w) := by
  rw [sec, incE_actE]; exact D.centre.sec_push D.centre g.φ g.comm _

/-- **Definition 3.11: `g ∗ (a, v, η) = (g ∗ (a, v), η ∘ g⁻¹)`.** -/
def act (p : D.ParSp 0) : D.ParSp 0 :=
  (mapN g.φ D.𝒟 D.𝒟 p.1, (D.family.𝔡.ρ (D.incl g) p.2.1, D.actE g 0 p.2.2))

lemma surfPar_act (p : D.ParSp 0) :
    D.surfPar (D.act g p) = D.family.act (D.incl g) (D.surfPar p) := rfl

lemma secOf_act (p : D.ParSp 0) : D.secOf (D.act g p) = pushSec g.φ (D.secOf p) := D.sec_actE g _

/-- `(η ∘ g⁻¹) ∘ g = η`. -/
lemma secOf_act_apply (p : D.ParSp 0) (z : α.dom.S) :
    (D.secOf (D.act g p) (g.φ.φ z) : E) = D.secOf p z := by
  rw [secOf_act]; exact pushSec_apply g.φ _ z

/-- The neck coordinates of the atlas are permuted and rotated by `g`. -/
lemma neckMap : NeckMap g.φ D.A D.A (rot g.φ D.𝒟 D.𝒟) :=
  NeckMap.of_mapsDisks (𝒟 := D.𝒟) (𝒟' := D.𝒟) (D.mapsDisks g) g.comm D.neck_eq D.neck_eq fun x => by
    rw [D.neckQ_eq, D.neckQ_eq, nodalMap_coe, g.comm]

lemma norm_mapN_lt {a : α.dom.nodes → ℂ} {r : ℝ} (ha : ‖a‖ < r) :
    ‖mapN g.φ D.𝒟 D.𝒟 a‖ < r :=
  (pi_norm_lt_iff ((norm_nonneg _).trans_lt ha)).2 fun e =>
    (D.mapsDisks g).norm_mapN_lt (fun e => (norm_le_pi_norm _ e).trans_lt ha) e

include hβ in
/-- `π_{g ∗ a}(η ∘ g⁻¹) = η ∘ g⁻¹` if `π_a η = η`. -/
lemma projSec_push {a : α.dom.nodes → ℂ} (ha : ‖a‖ < HolAtlas.neckRadius D.σ) {η : Section E α.dom}
    (h : HolAtlas.projSec D.A β a η = η) :
    HolAtlas.projSec D.A β (mapN g.φ D.𝒟 D.𝒟 a) (pushSec g.φ η) = pushSec g.φ η := by
  have hn : ‖mapN g.φ D.𝒟 D.𝒟 a‖ < HolAtlas.neckRadius D.σ := D.norm_mapN_lt g ha
  have e := (D.neckMap g).projSec_pushSec (twisted_mapN g.φ D.𝒟 D.𝒟 a) hβ D.deep D.deep
    (HolAtlas.smallFor_of_lt ha) (HolAtlas.smallFor_of_lt ha) η
  rwa [h] at e

/-- **The set `O` is invariant under `G`.** -/
theorem act_mem_params {p : D.ParSp 0} (hp : p ∈ D.params o hβ) : D.act g p ∈ D.params o hβ := by
  obtain ⟨a, v, w⟩ := p
  obtain ⟨h1, h2, h3, h4⟩ := (D.mem_params_mk o hβ).1 hp
  refine (D.mem_params_mk o hβ (a := mapN g.φ D.𝒟 D.𝒟 a) (v := D.family.𝔡.ρ (D.incl g) v)
    (w := D.actE g 0 w)).2 ⟨D.family.invariant (D.incl g) _ h1, D.norm_mapN_lt g h2, ?_, ?_⟩
  · rw [incE_actE]; exact D.invariant_U g _ h3
  · rw [sec_actE]; exact D.projSec_push hβ g h2 h4

theorem act_one (p : D.ParSp 0) : D.act 1 p = p := by
  refine D.ext_par ?_ ?_
  · rw [surfPar_act, map_one]; exact D.family.act_one _
  · rw [secOf_act]; rfl

/-- **Functoriality**: `(f g) ∗ p = f ∗ (g ∗ p)`. -/
theorem act_mul (f g : StableMap.Iso α α) (p : D.ParSp 0) :
    D.act (f * g) p = D.act f (D.act g p) := by
  refine D.ext_par ?_ ?_
  · rw [surfPar_act, surfPar_act, surfPar_act, map_mul]; exact D.family.act_mul _ _ _
  · rw [secOf_act, secOf_act, secOf_act]; rfl

/-- **The action of `G` on `O`.** -/
instance instMulActionParams : MulAction (StableMap.Iso α α) (D.params o hβ) where
  smul g p := ⟨D.act g p.1, D.act_mem_params o hβ g p.2⟩
  one_smul p := Subtype.ext (D.act_one p.1)
  mul_smul f g p := Subtype.ext (D.act_mul f g p.1)

lemma smul_val (p : D.params o hβ) : (g • p).1 = D.act g p.1 := rfl

lemma continuous_act : Continuous (D.act g) := by
  have h1 : Continuous fun a : α.dom.nodes → ℂ => mapN g.φ D.𝒟 D.𝒟 a :=
    continuous_pi fun e => continuous_const.mul (continuous_apply _)
  exact (h1.comp continuous_fst).prodMk
    (((D.family.𝔡.ρ (D.incl g)).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      ((D.actE g 0).continuous.comp (continuous_snd.comp continuous_snd)))

/-- The action as an sc-operator of `N ⊕ (E ⊕ E_u)`. -/
def actOp : ScOperator D.ParSp D.ParSp where
  lvl k := ((ContinuousLinearMap.pi fun e => (ContinuousLinearMap.mul ℝ ℂ
      (twist g.φ D.𝒟 D.𝒟 (preNode g.φ e))).comp (ContinuousLinearMap.proj (nodeOf (preNode g.φ e))) :
        (α.dom.nodes → ℂ) →L[ℝ] (α.dom.nodes → ℂ))).prodMap
    (((D.family.𝔡.ρ (D.incl g)).restrictScalars ℝ).prodMap (D.actE g k : D.Eu k →L[ℝ] D.Eu k))
  incl_comm k x := Prod.ext rfl (Prod.ext rfl ((D.actE g).incl_comm k x.2.2))

lemma actOp_apply (p : D.ParSp 0) : D.actOp g 0 p = D.act g p := rfl

/-- **The action is sc-smooth.** -/
theorem isScSmooth_act {s : Set (D.ParSp 0)} (hs : IsScDomain D.ParSp s) :
    IsScSmooth s (D.act g) := (D.actOp g).isScSmooth hs

end GoodData

end GWMemoir.General
