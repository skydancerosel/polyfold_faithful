import GWMemoir.GwIsoFormBun
import GWMemoir.NTParDom
import GWMemoir.P1NP312Unif
import GWMemoir.P1TripUnif
import GWMemoir.P1CornerUnif

/-!
# Bundle data on the nodal charts of `Z_{0,3}(ℙ¹, [ℙ¹])` from a family of fibre projections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the projection
`ρ_a` of the hat gluing onto the fibre over the glued domain, Theorem 2.50, pp. 49–52) and §3.6
(the bundle `W` near a nodal map, pp. 91–98), read through the 2021 book, Definitions 2.6.1–2.6.8
and Proposition 2.6.8 (pull-backs of strong bundles).

On a nodal chart the fibre over a point with gluing parameters `a` is the image `ρ_a(F)` of a
projection of the space `F` of forms on the nodal domain.  The construction of
`GWMemoir.GwIsoFormBun` uses of the family `ρ_a` only that it is an sc-smooth family of
sc-operators, idempotent over a disc, the identity at `a = 0`.  Here it is carried out with the
gluing parameters in any finite-dimensional space `V` (one parameter for a chart with one node,
`ℂ × ℂ` for the corner charts), with trivial isotropy:

* `P1FibFam V`: an sc-Banach space `X`, a radius `r > 0`, sc-operators `P_a` (`a ∈ V`) with
  `(a, ξ) ↦ P_a ξ` sc-smooth on `{‖a‖ < r} ⊂ V ⊕ X`, `P_a ∘ P_a = P_a` there, `P_0 = id`;
  `p1fFam_id`: the identity family (a witness).
* **`p1f_R_isStrongBundleRetraction`**: `R(a, ξ) = (a, P_a ξ)` is a strong bundle retraction on
  `{‖a‖ < r} ◁ X`; **`p1fBundleD`**: the strong bundle `K_D → D` with fibre `P_a(X)` over `a`.
* **`p1fData`**: for every uniformizer `Ψ` with trivial action and every sc-smooth map
  `par : O_Ψ → D` (the gluing parameters of the points of `O_Ψ`), the bundle data `par*K_D` of
  `GWMemoir.GwIsoBunGen`, `F = ULift X₀`, `L(q) = P_{par q}(X₀)` (`p1fData_mem_L`); over
  `par q = 0` the fibre is all of `X₀` (`p1fData_L_zero`).
* `p1f_par_isScSmoothMap`: for a uniformizer on a retract `O` (`saUPolyR`), the restriction of a
  linear sc-operator `L` with `‖L x‖ < r` on `O` is an sc-smooth parameter map.
* **`p1BunData_N`**, **`p1BunData_T`**, **`p1BunData_C`**: the bundle data on the chart
  uniformizers `p1npUnif` (one node, parameter `a ∈ ℂ`), `p1TripUnif` (`D₁₂₃`, parameter
  `a ∈ ℂ^1`, the coordinate `λ` of the marked point is not a gluing parameter) and `p1CornerUnif`
  (two nodes, `(a₁, a₂) ∈ ℂ × ℂ`), for a family `Φ` whose radius bounds the gluing parameters of
  the chart; `p1BunData_N_mem_L`: the fibre over `(a, η)` is `P_a(X₀)`.
* `p1BunN_witness`: the identity family, with any radius.

## What is not built here

The family `ρ_a` of the memoir on the forms `ntFib` of a tree chart (`GWMemoir.NTFill`) — the
fibre splicing for a nonconstant main component — is not formalized; the results take a family
`Φ : P1FibFam V` as argument.  The identity family satisfies the hypotheses, but its fibres are
the forms on the nodal domain, not on the glued one.

The hypotheses `h47`, `hch`, `hfi` of `mb_crProps` / `mb_index_4_6` on these charts are not
derived here.  They need, beyond `Φ = ρ_a`: the statement that the filled section `ntFill` of
`GWMemoir.NTFill` is a filling (`IsFilling2021`) of the section for the retraction
`(a, ξ) ↦ (a, ρ_a ξ)`, and Propositions 4.23 and 4.25 at every smooth point of the chart, while
`NTFinMain` and `P1NCProps` give them at the centre of the chart only.  The link between the
zeros of the section over `a ≠ 0` and the holomorphic glued maps is not treated here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace GWMemoir

open StrongBundle
open Neck (IsCutoff)

/-- **A family of sc-projections** with parameters in `V`: an sc-Banach space `X`, a radius
`r > 0`, sc-operators `P_a` with `(a, ξ) ↦ P_a ξ` sc-smooth on `{‖a‖ < r} ⊂ V ⊕ X`,
`P_a ∘ P_a = P_a` for `‖a‖ < r` and `P_0 = id`. -/
structure P1FibFam (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    where
  /-- The sc-Banach space of the forms. -/
  X : ScBanach
  /-- The radius of the disc of parameters. -/
  r : ℝ
  r_pos : 0 < r
  /-- The projections. -/
  P : V → ScOperator X X
  smooth : IsScSmooth (E := parDom V X) (F := X) (parU V X r) fun p => P p.1 0 p.2
  idem : ∀ a : V, ‖a‖ < r → ∀ x : X 0, P a 0 (P a 0 x) = P a 0 x
  zero : ∀ x : X 0, P 0 0 x = x

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The identity family** `P_a = id` on any sc-Banach space, any radius `r > 0`. -/
def p1fFam_id (X : ScBanach) {r : ℝ} (hr : 0 < r) : P1FibFam V where
  X := X
  r := r
  r_pos := hr
  P _ := ScOperator.id X
  smooth := ((V |> ScBanach.const).prodSndOp X).isScSmooth isScDomain_parU
  idem _ _ _ := rfl
  zero _ := rfl

/-! ## 1. The strong bundle retraction over the disc -/

section Retraction

variable (Φ : P1FibFam V)

/-- The disc `D = {‖a‖ < r} ⊂ V` of the parameters. -/
def p1fD : Set ((ScBanach.const V) 0) := {a | ‖a‖ < Φ.r}

lemma p1fD_relOpen : IsRelOpenInQuadrant (ScBanach.const V) univ (p1fD Φ) :=
  ⟨isPartialQuadrant_univ _, p1fD Φ, isOpen_lt continuous_norm continuous_const,
    (inter_univ _).symm⟩

lemma p1fD_prod (X : ScBanach) : p1fD Φ ×ˢ (univ : Set (X 0)) = parU V X Φ.r := by
  ext p
  simp only [mem_prod, mem_univ, and_true]
  rfl

lemma p1f_zero_mem_D : (0 : V) ∈ p1fD Φ := by
  change ‖(0 : V)‖ < Φ.r
  rw [norm_zero]; exact Φ.r_pos

/-- **The strong bundle retraction** `R(a, ξ) = (a, P_a ξ)` of `D ◁ X`. -/
def p1fR (p : (ScBanach.const V) 0 × Φ.X 0) : (ScBanach.const V) 0 × Φ.X 0 :=
  (p.1, Φ.P p.1 0 p.2)

/-- **`(a, ξ) ↦ P_a ξ` is sc-smooth on `V ⊕ X¹`**. -/
theorem p1f_smooth_one :
    IsScSmooth (E := parDom V Φ.X.shift) (F := Φ.X.shift) (parU V Φ.X.shift Φ.r)
      fun p => Φ.P p.1 1 p.2 := by
  have h := Φ.smooth.shift isScDomain_parU
  have hdom : IsScDomain (parDom V Φ.X.shift) (parU V Φ.X.shift Φ.r) := isScDomain_parU
  refine h.congr hdom fun p _ => ?_
  apply levelMap_eq_of_toBase_eq
  exact (Φ.P p.1).toBase_comm 1 p.2

/-- **`R` is a strong bundle retraction** on `D ◁ X` (Definition 2.6.1 of the book). -/
theorem p1f_R_isStrongBundleRetraction :
    IsStrongBundleRetraction (E := ScBanach.const V) (F := Φ.X) (p1fD Φ) (p1fR Φ) where
  mapsTo p hp := ⟨hp.1, mem_univ _⟩
  fst_independent _ _ _ _ := rfl
  fiber_linear u _ := ⟨fun h h' => map_add (Φ.P u 0) h h', fun c h => map_smul (Φ.P u 0) c h⟩
  preserves_filtration m k _ u _ hum h hh := by
    obtain ⟨h', rfl⟩ := hh
    exact ⟨hum, Φ.P u k h', (Φ.P u).toBase_comm k h'⟩
  isScSmooth_zero := by
    rw [p1fD_prod]
    have hU : IsScDomain (parDom V Φ.X) (parU V Φ.X Φ.r) := isScDomain_parU
    exact ((((ScBanach.const V).prodFstOp Φ.X).isScSmooth hU).scPair hU Φ.smooth).congr hU
      fun _ _ => rfl
  isScSmooth_one := by
    rw [p1fD_prod]
    have hU : IsScDomain (parDom V Φ.X.shift) (parU V Φ.X.shift Φ.r) := isScDomain_parU
    refine IsScSmooth.congr hU ?_ ((((ScBanach.const V).prodFstOp Φ.X.shift).isScSmooth
      hU).scPair hU (p1f_smooth_one Φ))
    intro p _
    refine Prod.ext rfl ?_
    change Φ.P p.1 1 p.2 = Function.invFun (Φ.X.toBase 1) (Φ.P p.1 0 (Φ.X.toBase 1 p.2))
    rw [← (Φ.P p.1).toBase_comm 1, Function.leftInverse_invFun (Φ.X.toBase_injective 1)]
  idem p hp := Prod.ext rfl (Φ.idem p.1 hp.1 p.2)

/-- **The points of `K = R(D ◁ X)`**: `‖a‖ < r` and `P_a ξ = ξ`. -/
theorem p1f_mem_K_iff (p : (ScBanach.const V) 0 × Φ.X 0) :
    p ∈ p1fR Φ '' (p1fD Φ ×ˢ univ) ↔ p.1 ∈ p1fD Φ ∧ Φ.P p.1 0 p.2 = p.2 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1, Φ.idem q.1 hq.1 q.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p, ⟨h1, mem_univ _⟩, Prod.ext rfl h2⟩

/-- The base retraction of `R` is the identity of `D`. -/
theorem p1f_baseRetract :
    ((p1f_R_isStrongBundleRetraction Φ).baseRetraction (p1fD_relOpen Φ)).retract = p1fD Φ := by
  ext a
  rw [ScRetraction.mem_retract_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

end Retraction

/-! ## 2. The strong bundle `K_D → D` -/

section BundleD

variable (Φ : P1FibFam V)

/-- The centre `0` of the disc. -/
def p1fD0 : p1fD Φ := ⟨0, p1f_zero_mem_D Φ⟩

/-- **The disc `D` as an M-polyfold** (on `ULift`), with its single chart. -/
abbrev p1fPD : MPolyfold (ULift.{1} (p1fD Φ)) :=
  saUPolyR (p1fD_relOpen Φ).isScRetract (p1fD0 Φ)

/-- The fibre `P_a(X) = ker(P_a - 1)`, a closed subspace of `X₀`. -/
def p1fL (a : V) : Submodule ℝ (Φ.X 0) :=
  LinearMap.ker ((Φ.P a 0 - ContinuousLinearMap.id ℝ _ : Φ.X 0 →L[ℝ] Φ.X 0) :
    Φ.X 0 →ₗ[ℝ] Φ.X 0)

lemma p1f_mem_L {a : V} {ξ : Φ.X 0} : ξ ∈ p1fL Φ a ↔ Φ.P a 0 ξ = ξ := by
  rw [p1fL, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero]

lemma p1f_isClosed_L (a : V) : IsClosed (p1fL Φ a : Set (Φ.X 0)) :=
  ContinuousLinearMap.isClosed_ker _

instance p1f_completeSpace_L (a : V) : CompleteSpace (p1fL Φ a) :=
  (p1f_isClosed_L Φ a).completeSpace_coe

/-- **The total space** `K_D = {(a, ξ) : ‖a‖ < r, P_a ξ = ξ}`. -/
def p1fKDset : Set (ULift.{1} (p1fD Φ) × Φ.X 0) :=
  {p | Φ.P p.1.down.1 0 p.2 = p.2}

/-- The total space as a type. -/
abbrev p1fKD : Type 1 := p1fKDset Φ

local notation "KD" => p1fKD Φ

/-- The projection `K_D → D`. -/
def p1fpD : KD → ULift.{1} (p1fD Φ) := fun k => k.1.1

/-- The fibre of `K_D` over `x` is `P_a(X)`, `a = x`. -/
def p1fFibEquiv (x : ULift.{1} (p1fD Φ)) :
    (p1fpD Φ ⁻¹' {x}) ≃ p1fL Φ x.down.1 where
  toFun v := ⟨v.1.1.2, (p1f_mem_L Φ).2 (by
    have h : v.1.1.1 = x := v.2
    have h2 : Φ.P v.1.1.1.down.1 0 v.1.1.2 = v.1.1.2 := v.1.2
    rw [h] at h2; exact h2)⟩
  invFun w := ⟨⟨(x, w.1), (p1f_mem_L Φ).1 w.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨x', ξ⟩, hk⟩, h⟩
    have h' : x' = x := h
    subst h'
    rfl
  right_inv _ := rfl

instance p1f_addFib (x : ULift.{1} (p1fD Φ)) : AddCommGroup (p1fpD Φ ⁻¹' {x}) :=
  (p1fFibEquiv Φ x).addCommGroup

instance p1f_modFib (x : ULift.{1} (p1fD Φ)) : Module ℝ (p1fpD Φ ⁻¹' {x}) :=
  (p1fFibEquiv Φ x).module ℝ

/-- The fibre of `K_D` over `x` and `P_a(X)`, as a topological linear isomorphism. -/
def p1fFibCLE (x : ULift.{1} (p1fD Φ)) :
    (p1fpD Φ ⁻¹' {x}) ≃L[ℝ] p1fL Φ x.down.1 where
  toLinearEquiv := (p1fFibEquiv Φ x).linearEquiv ℝ
  continuous_toFun :=
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun :=
    ((continuous_const.prodMk (continuous_subtype_val)).subtype_mk _).subtype_mk _

/-- A point of `K_D`. -/
def p1fK0 : KD := ⟨(ULift.up (p1fD0 Φ), 0), map_zero _⟩

open scoped Classical in
/-- The bundle chart `(x, ξ) ↦ (x, ξ)` onto `R(D ◁ X)`. -/
def p1fChartPE : PartialEquiv KD ((ScBanach.const V) 0 × Φ.X 0) where
  toFun k := (k.1.1.down.1, k.1.2)
  invFun p := if h : p.1 ∈ p1fD Φ ∧ Φ.P p.1 0 p.2 = p.2 then
      ⟨(ULift.up ⟨p.1, h.1⟩, p.2), h.2⟩ else p1fK0 Φ
  source := univ
  target := p1fR Φ '' (p1fD Φ ×ˢ univ)
  map_source' k _ := (p1f_mem_K_iff Φ _).2 ⟨k.1.1.down.2, k.2⟩
  map_target' _ _ := mem_univ _
  left_inv' k _ := by
    have h : k.1.1.down.1 ∈ p1fD Φ ∧ Φ.P k.1.1.down.1 0 k.1.2 = k.1.2 := ⟨k.1.1.down.2, k.2⟩
    simp only [dif_pos h]
  right_inv' p hp := by
    have h := (p1f_mem_K_iff Φ p).1 hp
    simp only [dif_pos h]

/-- **The strong bundle chart of `K_D`** over the chart of `D`, with the strong bundle retraction
`R(a, ξ) = (a, P_a ξ)`. -/
def p1fChart : StrongBundleChart (p1fPD Φ) (p1fpD Φ) where
  φ := saURetractChart (p1fD_relOpen Φ).isScRetract (p1fD0 Φ)
  isChart := (p1fPD Φ).isChart_of_mem (mem_singleton _)
  F := Φ.X
  U := p1fD Φ
  R := p1fR Φ
  relOpen := p1fD_relOpen Φ
  isRetraction := p1f_R_isStrongBundleRetraction Φ
  base_retract := p1f_baseRetract Φ
  toPartialEquiv := p1fChartPE Φ
  source_eq := preimage_univ.symm
  target_eq := rfl
  continuousOn_toFun := ((continuous_subtype_val.comp (continuous_uliftDown.comp
    (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val)).continuousOn
  continuousOn_invFun := by
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (p1fR Φ '' (p1fD Φ ×ˢ univ)).domRestrict (p1fChartPE Φ).symm =
        fun q => ⟨(ULift.up ⟨q.1.1, ((p1f_mem_K_iff Φ _).1 q.2).1⟩, q.1.2),
          ((p1f_mem_K_iff Φ _).1 q.2).2⟩ := by
      funext q
      change (if h : (q : (ScBanach.const V) 0 × Φ.X 0).1 ∈ p1fD Φ ∧
          Φ.P (q : (ScBanach.const V) 0 × Φ.X 0).1 0 (q : (ScBanach.const V) 0 × Φ.X 0).2 =
            (q : (ScBanach.const V) 0 × Φ.X 0).2 then _ else _) = _
      rw [dif_pos ((p1f_mem_K_iff Φ _).1 q.2)]
    change Continuous ((p1fR Φ '' (p1fD Φ ×ˢ univ)).domRestrict (p1fChartPE Φ).symm)
    rw [e]
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_uliftUp.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    · exact continuous_snd.comp continuous_subtype_val
  covers _ _ := rfl
  fiber_linear x _ := by
    have e : (fun v : p1fpD Φ ⁻¹' {x} => ((p1fChartPE Φ) v).2) =
        fun v => ((p1fL Φ x.down.1).subtype.comp
          ((p1fFibEquiv Φ x).linearEquiv ℝ).toLinearMap) v := rfl
    rw [e]
    exact LinearMap.isLinear _

/-- **The strong bundle `K_D → D`** with fibre `P_a(X)` over `a`, and its one chart. -/
def p1fBundleD : StrongBundle (p1fPD Φ) (p1fpD Φ) where
  continuous := continuous_fst.comp continuous_subtype_val
  surjective x := ⟨⟨(x, 0), map_zero _⟩, rfl⟩
  banachable x := ⟨p1fL Φ x.down.1, inferInstance, inferInstance,
    inferInstance, ⟨p1fFibCLE Φ x⟩⟩
  atlas :=
    { charts := {p1fChart Φ}
      compatible := by
        rintro c hc c' hc'
        rw [mem_singleton_iff.1 hc, mem_singleton_iff.1 hc']
        exact StrongBundleChart.compatible_self _
      cover := fun _ => ⟨p1fChart Φ, mem_singleton _, mem_univ _⟩ }

/-- The fibre `L(a) ⊂ F = ULift X₀`: `P_a(X₀)` in the universe of the base. -/
def p1fLU (a : V) : Submodule ℝ (ULift.{1} (Φ.X 0)) :=
  (p1fL Φ a).comap
    (ContinuousLinearEquiv.ulift : ULift.{1} (Φ.X 0) ≃L[ℝ] Φ.X 0).toLinearEquiv.toLinearMap

lemma p1f_mem_LU {a : V} {v : ULift.{1} (Φ.X 0)} :
    v ∈ p1fLU Φ a ↔ Φ.P a 0 v.down = v.down := p1f_mem_L Φ

/-- `P_a(X₀) ≃L L(a)`. -/
def p1fUpCLE (a : V) : p1fL Φ a ≃L[ℝ] p1fLU Φ a :=
  ContinuousLinearEquiv.equivOfInverse
    ((((ContinuousLinearEquiv.ulift.symm : Φ.X 0 ≃L[ℝ] ULift.{1} (Φ.X 0)) :
      Φ.X 0 →L[ℝ] ULift.{1} (Φ.X 0)).comp
      (p1fL Φ a).subtypeL).codRestrict _ fun v => v.2)
    ((((ContinuousLinearEquiv.ulift : ULift.{1} (Φ.X 0) ≃L[ℝ] Φ.X 0) :
      ULift.{1} (Φ.X 0) →L[ℝ] Φ.X 0).comp
      (p1fLU Φ a).subtypeL).codRestrict _ fun v => v.2)
    (fun _ => rfl) fun _ => rfl

/-- At the parameter `0` the fibre is all of `X₀`. -/
theorem p1fL_zero : p1fL Φ 0 = ⊤ :=
  eq_top_iff.2 fun ξ _ => (p1f_mem_L Φ).2 (Φ.zero ξ)

end BundleD

/-! ## 3. The bundle data over a uniformizer with trivial isotropy -/

section Data

variable (Φ : P1FibFam V) {C : GroupoidalCategory.{1}} (Ψ : C.Uniformizer)
  (par : Ψ.O → ULift.{1} (p1fD Φ)) (hpar : Ψ.P.IsScSmoothMap (p1fPD Φ) par)
  (hact : ∀ (g : Ψ.G) (x : Ψ.O), g • x = x)

/-- The total space `par*K_D = {(q, k) ∈ O × K_D : p(k) = par(q)}`. -/
abbrev p1fK : Type 1 := pullbackSpace (p1fpD Φ) par

instance p1fK_paracompact : ParacompactSpace (p1fK Φ Ψ par) :=
  (p1fBundleD Φ).paracompactSpace_pullback Ψ.P par

/-- The action of `G` on `par*K_D`, trivial. -/
instance p1fK_mulAction : MulAction Ψ.G (p1fK Φ Ψ par) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

include hact in
/-- `L(q) = P_{par q}(X₀)`, with `G` acting trivially. -/
def p1fRep : GwIsoBunRep Ψ (ULift.{1} (Φ.X 0)) where
  L q := p1fLU Φ (par q).down.1
  isClosed_L _ := (p1f_isClosed_L Φ _).preimage ContinuousLinearEquiv.ulift.continuous
  act _ := ContinuousLinearMap.id ℝ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem g p _ h := by rw [hact g p]; exact h

/-- **The bundle data `par*K_D` over `Ψ`** (Proposition 2.6.8 of the book): the fibre over `q` is
`P_a(X₀)`, `a = par q` the gluing parameters of `q`; `G` acts trivially. -/
def p1fData : GwIsoBunData Ψ (ULift.{1} (Φ.X 0)) where
  rep := p1fRep Φ Ψ par hact
  K := p1fK Φ Ψ par
  p := pullbackProj (p1fpD Φ) par
  B := (p1fBundleD Φ).pullback hpar
  p_smul g k := (hact g _).symm
  isStrongBundleMap_smul g := by
    have e : (fun x : Ψ.O => g • x) = _root_.id := funext (hact g)
    rw [e]
    exact isStrongBundleMap_pullbackPair (p1fBundleD Φ) hpar Ψ.P.isScSmoothMap_id
      ((p1fBundleD Φ).isStrongBundleMap_pullbackProj' hpar)
  fiber q := (pullbackFiberCLE q).trans ((p1fFibCLE Φ (par q)).trans (p1fUpCLE Φ (par q).down.1))
  fiber_smul _ _ := rfl

theorem p1fData_mem_L (q : Ψ.O) (ξ : ULift.{1} (Φ.X 0)) :
    ξ ∈ (p1fData Φ Ψ par hpar hact).rep.L q ↔ Φ.P (par q).down.1 0 ξ.down = ξ.down :=
  p1f_mem_L Φ

/-- **Over the nodal parameter `a = 0` the fibre is all of `X₀`.** -/
theorem p1fData_L_zero {q : Ψ.O} (hq : (par q).down.1 = 0) :
    (p1fData Φ Ψ par hpar hact).rep.L q = ⊤ :=
  eq_top_iff.2 fun v _ => (p1fData_mem_L Φ Ψ par hpar hact q v).2 (by rw [hq]; exact Φ.zero _)

end Data

/-! ## 4. Parameter maps on retracts and the bundle data of a nodal chart -/

section Par

variable (Φ : P1FibFam V) {W : ScBanach} {CW : Set (W 0)} {O : Set (W 0)}
  (hO : IsScRetract W CW O) (o₀ : O) (L : ScOperator W (ScBanach.const V))
  (hL : ∀ x ∈ O, ‖L 0 x‖ < Φ.r)

/-- The parameter map `q ↦ L q` on a retract `O`, with values in the disc. -/
def p1fPar (q : ULift.{1} O) : ULift.{1} (p1fD Φ) := ULift.up ⟨L 0 q.down.1, hL _ q.down.2⟩

/-- **The parameter map is sc-smooth**: it is the restriction of the sc-operator `L`. -/
theorem p1f_par_isScSmoothMap :
    (saUPolyR hO o₀).IsScSmoothMap (p1fPD Φ) (p1fPar Φ L hL) :=
  saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
    (L.isScSmooth (isScDomain_univ _)) (fun _ _ => trivial) fun _ _ => rfl

end Par

/-! ## 5. The three nodal chart types -/

section Charts

/-! ### The chart at a ghost bubble (one node) -/

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (s : Fin 3) {c : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (hS : P1NPSig hA δ h0 hmono hD r) (h1 : ∀ j, A.s0 j = 1)
  (Φ : P1FibFam ℂ) (hΦ : saA1 hG ≤ Φ.r)

/-- The gluing parameter `(a, η) ↦ a` of the one-node chart. -/
abbrev p1nParOp : ScOperator ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD))
    (ScBanach.const ℂ) :=
  (ScBanach.const ℂ).prodFstOp _

include hΦ in
lemma p1n_par_lt : ∀ x ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r,
    ‖p1nParOp hA δ h0 hmono hD 0 x‖ < Φ.r := fun _ hx =>
  lt_of_lt_of_le ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hx).1 hΦ

/-- **The bundle data on the one-node chart** `p1npUnif` (Proposition 2.6.8 of the book): over
`(a, η)` the fibre `P_a(X₀)` of a family of fibre projections `Φ` with `saA1 ≤ r_Φ`. -/
def p1BunData_N :
    GwIsoBunData (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1) (ULift.{1} (Φ.X 0)) :=
  p1fData Φ _ (p1fPar Φ (p1nParOp hA δ h0 hmono hD) (p1n_par_lt hA δ h0 hmono hD hG hσ hδ0 hβ Φ hΦ))
    (p1f_par_isScSmoothMap Φ (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r)
      (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos) _ _)
    fun _ _ => rfl

/-- **The fibre of `p1BunData_N` over `(a, η)` is `P_a(X₀)`.** -/
theorem p1BunData_N_mem_L (q : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).O)
    (ξ : ULift.{1} (Φ.X 0)) :
    ξ ∈ (p1BunData_N hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1 Φ hΦ).rep.L q ↔
      Φ.P q.down.1.1 0 ξ.down = ξ.down :=
  p1f_mem_L Φ

end N

/-! ### The chart at `D₁₂₃` -/

section T

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) {κ₀ : ℂ} {c : p1Conf3} {r : ℝ}
  (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
  (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
  (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1) (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀)
  (Φ : P1FibFam (Fin sphTree2.k → ℂ)) (hΦ : saA1 (p1nb_glueCharts C) ≤ Φ.r)

/-- The gluing parameters `(λ, a, η) ↦ a` of the chart at `D₁₂₃` (`λ` moves the marked point). -/
abbrev p1tParOp : ScOperator (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C))
    (ScBanach.const (Fin sphTree2.k → ℂ)) :=
  { lvl := fun _ => (ContinuousLinearMap.snd ℝ ℂ (Fin sphTree2.k → ℂ)).comp
      (ContinuousLinearMap.fst ℝ _ _)
    incl_comm := fun _ _ => rfl }

include hΦ in
lemma p1t_par_lt : ∀ x ∈ p1tuO C hβ Λ₀ κ₀ r, ‖p1tParOp C 0 x‖ < Φ.r := fun _ hx =>
  lt_of_lt_of_le ((p1tuO_mem_iff C hβ).1 hx).2.2 hΦ

/-- **The bundle data on the chart at `D₁₂₃`** `p1TripUnif`: over `(λ, a, η)` the fibre
`P_a(X₀)` of a family of fibre projections `Φ` with `saA1 ≤ r_Φ`. -/
def p1BunData_T :
    GwIsoBunData (p1TripUnif C hle hβ hΛ hR hS hE h1 hΛo hκ) (ULift.{1} (Φ.X 0)) :=
  p1fData Φ _ (p1fPar Φ (p1tParOp C) (p1t_par_lt C hβ Φ hΦ))
    (p1f_par_isScSmoothMap Φ (p1tu_isScRetract C hβ hΛo κ₀ r) (p1tuO0 C hβ hκ hR.pos) _ _)
    fun _ _ => rfl

end T

/-! ### The corner chart -/

section Cor

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hLoc : C.L = p1NLoc)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  (hD : P1csgRad C r) (τ : Equiv.Perm (Fin 3))
  (Φ : P1FibFam (ℂ × ℂ)) (hΦ : p1cuRho C ≤ Φ.r)

/-- The two gluing parameters `(a₁, a₂, η) ↦ (a₁, a₂)` of the corner chart. -/
abbrev p1cParOp : ScOperator (parDom (ℂ × ℂ) (ntEuSc C)) (ScBanach.const (ℂ × ℂ)) :=
  (ScBanach.const _).prodFstOp _

include hΦ in
lemma p1c_par_lt : ∀ x ∈ p1cuO C hβ r, ‖p1cParOp C 0 x‖ < Φ.r := fun _ hx =>
  lt_of_lt_of_le ((p1cuO_mem_iff C hβ).1 hx).2.2.2 hΦ

/-- **The bundle data on the corner chart** `p1CornerUnif`: over `(a₁, a₂, η)` the fibre
`P_{(a₁, a₂)}(X₀)` of a family of fibre projections `Φ` with `p1cuRho ≤ r_Φ`. -/
def p1BunData_C :
    GwIsoBunData (p1CornerUnif C h1 hLoc hβ hR hD τ) (ULift.{1} (Φ.X 0)) :=
  p1fData Φ _ (p1fPar Φ (p1cParOp C) (p1c_par_lt C hβ Φ hΦ))
    (p1f_par_isScSmoothMap Φ (p1cu_isScRetract C hβ r) (p1cuO0 C hβ hR.pos) _ _)
    fun _ _ => rfl

end Cor

/-- **The hypotheses on the family can be met**: the identity family on any sc-Banach space `X`
with radius `r₀ > 0` (it bounds the gluing parameters of each chart type when `r₀` is the
corresponding radius). -/
theorem p1BunN_witness (X : ScBanach) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ Φ : P1FibFam V, Φ.X = X ∧ Φ.r = r₀ ∧ ∀ a x, Φ.P a 0 x = x :=
  ⟨p1fFam_id X hr₀, rfl, rfl, fun _ _ => rfl⟩

end Charts

end GWMemoir
