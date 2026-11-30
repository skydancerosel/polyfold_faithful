import GWMemoir.GwIsoFibThm

/-!
# The bundle of a family of sc-projections over the self-node family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (the bundle `W` near a
nodal map, pp. 91–98) and §3.1 (the action of `R(z) = 1/z`, Definition 3.11), read through the
2021 book, Definitions 2.6.1–2.6.8.

The construction of `GWMemoir.GwIsoFibBun` uses of the family `π̂_{ρ(a)}` only that it is an
sc-smooth family of sc-operators, idempotent over a disc, the identity at `a = 0`, and that it
commutes with an action of `ℤ/2` by sc-operators.  Here it is carried out for any such family
(`GwIsoFormFam`):

* **`gwIsoFB_R_isStrongBundleRetraction`**: `R(a, ξ) = (a, P_a ξ)` is a strong bundle retraction
  on `{|a| < r} ◁ X` (Definition 2.6.1 of the book);
* **`gwIsoFB_bundleD`**: the strong bundle `K_D → D` over the disc `D = {|a| < r}` with fibre
  `P_a(X)` over `a`;
* **`gwIsoFB_isStrongBundleMap_act`**: `ℤ/2` acts on `K_D` by strong bundle maps covering the
  identity;
* `gwIsoFB_B`, `gwIsoFB_isStrongBundleMap_smul`: the pull-back to the core of the self-node family
  (`gwIsoLF_O`) along `q = (a, v) ↦ a`, with `ℤ/2` acting on both;
* `gwIsoFB_rep`, `gwIsoFB_data`: the bundle data of `GWMemoir.GwIsoBunGen`, with `F = ULift X₀`,
  `L(q) = P_a(X₀)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace GWMemoir

open Neck BasicConstruction StrongBundle

/-- **A family of sc-projections with an action of `ℤ/2`**: an sc-Banach space `X`, a radius
`r > 0`, sc-operators `P_a` with `(a, ξ) ↦ P_a ξ` sc-smooth on `{|a| < r} ⊂ ℂ ⊕ X`,
`P_a ∘ P_a = P_a` for `|a| < r`, `P_0 = id`, and an action of `ℤ/2` on `X` by sc-operators
commuting with every `P_a`. -/
structure GwIsoFormFam where
  /-- The sc-Banach space. -/
  X : ScBanach
  /-- The radius of the disc of parameters. -/
  r : ℝ
  r_pos : 0 < r
  /-- The projections. -/
  P : ℂ → ScOperator X X
  smooth : IsScSmooth (E := linFamDom X) (F := X) (linFamU X r) fun p => P p.1 0 p.2
  idem : ∀ a : ℂ, ‖a‖ < r → ∀ x : X 0, P a 0 (P a 0 x) = P a 0 x
  zero : ∀ x : X 0, P 0 0 x = x
  /-- The action of `ℤ/2`. -/
  act : Multiplicative (ZMod 2) → ScOperator X X
  act_one : ∀ x : X 0, act 1 0 x = x
  act_mul : ∀ (g h : Multiplicative (ZMod 2)) (x : X 0), act (g * h) 0 x = act g 0 (act h 0 x)
  comm : ∀ (g : Multiplicative (ZMod 2)) (a : ℂ) (x : X 0), P a 0 (act g 0 x) = act g 0 (P a 0 x)

/-! ## 1. The strong bundle retraction over the disc -/

section Retraction

variable (Φ : GwIsoFormFam)

/-- The disc `D = {|a| < r} ⊂ ℂ` of the parameters. -/
def gwIsoFB_D : Set ((ScBanach.const ℂ) 0) := {a | ‖a‖ < Φ.r}

lemma gwIsoFB_D_relOpen : IsRelOpenInQuadrant (ScBanach.const ℂ) univ (gwIsoFB_D Φ) :=
  ⟨isPartialQuadrant_univ _, gwIsoFB_D Φ, isOpen_lt continuous_norm continuous_const,
    (inter_univ _).symm⟩

lemma gwIsoFB_D_prod (X : ScBanach) : gwIsoFB_D Φ ×ˢ (univ : Set (X 0)) = linFamU X Φ.r := by
  ext p
  simp only [mem_prod, mem_univ, and_true]
  rfl

lemma gwIsoFB_zero_mem_D : (0 : ℂ) ∈ gwIsoFB_D Φ := by
  change ‖(0 : ℂ)‖ < Φ.r
  rw [norm_zero]; exact Φ.r_pos

/-- **The strong bundle retraction** `R(a, ξ) = (a, P_a ξ)` of `D ◁ X`. -/
def gwIsoFB_R (p : (ScBanach.const ℂ) 0 × Φ.X 0) : (ScBanach.const ℂ) 0 × Φ.X 0 :=
  (p.1, Φ.P p.1 0 p.2)

/-- **`(a, ξ) ↦ P_a ξ` is sc-smooth on `ℂ ⊕ X¹`**. -/
theorem gwIsoFB_smooth_one :
    IsScSmooth (E := linFamDom Φ.X.shift) (F := Φ.X.shift) (linFamU Φ.X.shift Φ.r)
      fun p => Φ.P p.1 1 p.2 := by
  have h := Φ.smooth.shift isScDomain_linFamU
  have hdom : IsScDomain (linFamDom Φ.X.shift) (linFamU Φ.X.shift Φ.r) := isScDomain_linFamU
  refine h.congr hdom fun p _ => ?_
  apply levelMap_eq_of_toBase_eq
  exact (Φ.P p.1).toBase_comm 1 p.2

/-- **`R` is a strong bundle retraction** on `D ◁ X` (Definition 2.6.1 of the book). -/
theorem gwIsoFB_R_isStrongBundleRetraction :
    IsStrongBundleRetraction (E := ScBanach.const ℂ) (F := Φ.X) (gwIsoFB_D Φ) (gwIsoFB_R Φ) where
  mapsTo p hp := ⟨hp.1, mem_univ _⟩
  fst_independent _ _ _ _ := rfl
  fiber_linear u _ := ⟨fun h h' => map_add (Φ.P u 0) h h', fun c h => map_smul (Φ.P u 0) c h⟩
  preserves_filtration m k _ u _ hum h hh := by
    obtain ⟨h', rfl⟩ := hh
    exact ⟨hum, Φ.P u k h', (Φ.P u).toBase_comm k h'⟩
  isScSmooth_zero := by
    rw [gwIsoFB_D_prod]
    have hU : IsScDomain (linFamDom Φ.X) (linFamU Φ.X Φ.r) := isScDomain_linFamU
    exact (((gwIsoFib_fstOp Φ.X).isScSmooth hU).scPair hU Φ.smooth).congr hU fun _ _ => rfl
  isScSmooth_one := by
    rw [gwIsoFB_D_prod]
    have hU : IsScDomain (linFamDom Φ.X.shift) (linFamU Φ.X.shift Φ.r) := isScDomain_linFamU
    refine IsScSmooth.congr hU ?_ (((gwIsoFib_fstOp Φ.X.shift).isScSmooth hU).scPair hU
      (gwIsoFB_smooth_one Φ))
    intro p _
    refine Prod.ext rfl ?_
    change Φ.P p.1 1 p.2 = Function.invFun (Φ.X.toBase 1) (Φ.P p.1 0 (Φ.X.toBase 1 p.2))
    rw [← (Φ.P p.1).toBase_comm 1, Function.leftInverse_invFun (Φ.X.toBase_injective 1)]
  idem p hp := Prod.ext rfl (Φ.idem p.1 hp.1 p.2)

/-- **The points of `K = R(D ◁ X)`**: `|a| < r` and `P_a ξ = ξ`. -/
theorem gwIsoFB_mem_K_iff (p : (ScBanach.const ℂ) 0 × Φ.X 0) :
    p ∈ gwIsoFB_R Φ '' (gwIsoFB_D Φ ×ˢ univ) ↔ p.1 ∈ gwIsoFB_D Φ ∧ Φ.P p.1 0 p.2 = p.2 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1, Φ.idem q.1 hq.1 q.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p, ⟨h1, mem_univ _⟩, Prod.ext rfl h2⟩

/-- The base retraction of `R` is the identity of `D`. -/
theorem gwIsoFB_baseRetract :
    ((gwIsoFB_R_isStrongBundleRetraction Φ).baseRetraction
      (gwIsoFB_D_relOpen Φ)).retract = gwIsoFB_D Φ := by
  ext a
  rw [ScRetraction.mem_retract_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

end Retraction

/-! ## 2. The strong bundle `K_D → D` -/

section BundleD

variable (Φ : GwIsoFormFam)

/-- The centre `0` of the disc. -/
def gwIsoFB_d0 : gwIsoFB_D Φ := ⟨0, gwIsoFB_zero_mem_D Φ⟩

/-- **The disc `D` as an M-polyfold** (on `ULift`), with its single chart. -/
abbrev gwIsoFB_PD : MPolyfold (ULift.{1} (gwIsoFB_D Φ)) :=
  saUPolyR (gwIsoFB_D_relOpen Φ).isScRetract (gwIsoFB_d0 Φ)

/-- The fibre `P_a(X) = ker(P_a - 1)`, a closed subspace of `X₀`. -/
def gwIsoFB_L (a : ℂ) : Submodule ℝ (Φ.X 0) :=
  LinearMap.ker ((Φ.P a 0 - ContinuousLinearMap.id ℝ _ : Φ.X 0 →L[ℝ] Φ.X 0) :
    Φ.X 0 →ₗ[ℝ] Φ.X 0)

lemma gwIsoFB_mem_L {a : ℂ} {ξ : Φ.X 0} : ξ ∈ gwIsoFB_L Φ a ↔ Φ.P a 0 ξ = ξ := by
  rw [gwIsoFB_L, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero]

lemma gwIsoFB_isClosed_L (a : ℂ) : IsClosed (gwIsoFB_L Φ a : Set (Φ.X 0)) :=
  ContinuousLinearMap.isClosed_ker _

instance gwIsoFB_completeSpace_L (a : ℂ) : CompleteSpace (gwIsoFB_L Φ a) :=
  (gwIsoFB_isClosed_L Φ a).completeSpace_coe

/-- **The total space** `K_D = {(a, ξ) : |a| < r, P_a ξ = ξ}`. -/
def gwIsoFB_KDset : Set (ULift.{1} (gwIsoFB_D Φ) × Φ.X 0) :=
  {p | Φ.P p.1.down.1 0 p.2 = p.2}

/-- The total space as a type. -/
abbrev gwIsoFB_KD : Type 1 := gwIsoFB_KDset Φ

local notation "KD" => gwIsoFB_KD Φ

/-- The projection `K_D → D`. -/
def gwIsoFB_pD : KD → ULift.{1} (gwIsoFB_D Φ) := fun k => k.1.1

/-- The fibre of `K_D` over `x` is `P_a(X)`, `a = x`. -/
def gwIsoFB_fibEquiv (x : ULift.{1} (gwIsoFB_D Φ)) :
    (gwIsoFB_pD Φ ⁻¹' {x}) ≃ gwIsoFB_L Φ x.down.1 where
  toFun v := ⟨v.1.1.2, (gwIsoFB_mem_L Φ).2 (by
    have h : v.1.1.1 = x := v.2
    have h2 : Φ.P v.1.1.1.down.1 0 v.1.1.2 = v.1.1.2 := v.1.2
    rw [h] at h2; exact h2)⟩
  invFun w := ⟨⟨(x, w.1), (gwIsoFB_mem_L Φ).1 w.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨x', ξ⟩, hk⟩, h⟩
    have h' : x' = x := h
    subst h'
    rfl
  right_inv _ := rfl

instance gwIsoFB_addFib (x : ULift.{1} (gwIsoFB_D Φ)) : AddCommGroup (gwIsoFB_pD Φ ⁻¹' {x}) :=
  (gwIsoFB_fibEquiv Φ x).addCommGroup

instance gwIsoFB_modFib (x : ULift.{1} (gwIsoFB_D Φ)) : Module ℝ (gwIsoFB_pD Φ ⁻¹' {x}) :=
  (gwIsoFB_fibEquiv Φ x).module ℝ

/-- The fibre of `K_D` over `x` and `P_a(X)`, as a topological linear isomorphism. -/
def gwIsoFB_fibCLE (x : ULift.{1} (gwIsoFB_D Φ)) :
    (gwIsoFB_pD Φ ⁻¹' {x}) ≃L[ℝ] gwIsoFB_L Φ x.down.1 where
  toLinearEquiv := (gwIsoFB_fibEquiv Φ x).linearEquiv ℝ
  continuous_toFun :=
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun :=
    ((continuous_const.prodMk (continuous_subtype_val)).subtype_mk _).subtype_mk _

/-- A point of `K_D`. -/
def gwIsoFB_k0 : KD := ⟨(ULift.up (gwIsoFB_d0 Φ), 0), map_zero _⟩

open scoped Classical in
/-- The bundle chart `(x, ξ) ↦ (x, ξ)` onto `R(D ◁ X)`. -/
def gwIsoFB_chartPE : PartialEquiv KD ((ScBanach.const ℂ) 0 × Φ.X 0) where
  toFun k := (k.1.1.down.1, k.1.2)
  invFun p := if h : p.1 ∈ gwIsoFB_D Φ ∧ Φ.P p.1 0 p.2 = p.2 then
      ⟨(ULift.up ⟨p.1, h.1⟩, p.2), h.2⟩ else gwIsoFB_k0 Φ
  source := univ
  target := gwIsoFB_R Φ '' (gwIsoFB_D Φ ×ˢ univ)
  map_source' k _ := (gwIsoFB_mem_K_iff Φ _).2 ⟨k.1.1.down.2, k.2⟩
  map_target' _ _ := mem_univ _
  left_inv' k _ := by
    have h : k.1.1.down.1 ∈ gwIsoFB_D Φ ∧ Φ.P k.1.1.down.1 0 k.1.2 = k.1.2 := ⟨k.1.1.down.2, k.2⟩
    simp only [dif_pos h]
  right_inv' p hp := by
    have h := (gwIsoFB_mem_K_iff Φ p).1 hp
    simp only [dif_pos h]

/-- **The strong bundle chart of `K_D`** over the chart of `D`, with the strong bundle retraction
`R(a, ξ) = (a, P_a ξ)`. -/
def gwIsoFB_chart : StrongBundleChart (gwIsoFB_PD Φ) (gwIsoFB_pD Φ) where
  φ := saURetractChart (gwIsoFB_D_relOpen Φ).isScRetract (gwIsoFB_d0 Φ)
  isChart := (gwIsoFB_PD Φ).isChart_of_mem (mem_singleton _)
  F := Φ.X
  U := gwIsoFB_D Φ
  R := gwIsoFB_R Φ
  relOpen := gwIsoFB_D_relOpen Φ
  isRetraction := gwIsoFB_R_isStrongBundleRetraction Φ
  base_retract := gwIsoFB_baseRetract Φ
  toPartialEquiv := gwIsoFB_chartPE Φ
  source_eq := preimage_univ.symm
  target_eq := rfl
  continuousOn_toFun := ((continuous_subtype_val.comp (continuous_uliftDown.comp
    (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val)).continuousOn
  continuousOn_invFun := by
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (gwIsoFB_R Φ '' (gwIsoFB_D Φ ×ˢ univ)).domRestrict (gwIsoFB_chartPE Φ).symm =
        fun q => ⟨(ULift.up ⟨q.1.1, ((gwIsoFB_mem_K_iff Φ _).1 q.2).1⟩, q.1.2),
          ((gwIsoFB_mem_K_iff Φ _).1 q.2).2⟩ := by
      funext q
      change (if h : (q : (ScBanach.const ℂ) 0 × Φ.X 0).1 ∈ gwIsoFB_D Φ ∧
          Φ.P (q : (ScBanach.const ℂ) 0 × Φ.X 0).1 0 (q : (ScBanach.const ℂ) 0 × Φ.X 0).2 =
            (q : (ScBanach.const ℂ) 0 × Φ.X 0).2 then _ else _) = _
      rw [dif_pos ((gwIsoFB_mem_K_iff Φ _).1 q.2)]
    change Continuous ((gwIsoFB_R Φ '' (gwIsoFB_D Φ ×ˢ univ)).domRestrict
      (gwIsoFB_chartPE Φ).symm)
    rw [e]
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_uliftUp.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    · exact continuous_snd.comp continuous_subtype_val
  covers _ _ := rfl
  fiber_linear x _ := by
    have e : (fun v : gwIsoFB_pD Φ ⁻¹' {x} => ((gwIsoFB_chartPE Φ) v).2) =
        fun v => ((gwIsoFB_L Φ x.down.1).subtype.comp
          ((gwIsoFB_fibEquiv Φ x).linearEquiv ℝ).toLinearMap) v := rfl
    rw [e]
    exact LinearMap.isLinear _

/-- **The strong bundle `K_D → D`** with fibre `P_a(X)` over `a`, and its one chart. -/
def gwIsoFB_bundleD : StrongBundle (gwIsoFB_PD Φ) (gwIsoFB_pD Φ) where
  continuous := continuous_fst.comp continuous_subtype_val
  surjective x := ⟨⟨(x, 0), map_zero _⟩, rfl⟩
  banachable x := ⟨gwIsoFB_L Φ x.down.1, inferInstance, inferInstance,
    inferInstance, ⟨gwIsoFB_fibCLE Φ x⟩⟩
  atlas :=
    { charts := {gwIsoFB_chart Φ}
      compatible := by
        rintro c hc c' hc'
        rw [mem_singleton_iff.1 hc, mem_singleton_iff.1 hc']
        exact StrongBundleChart.compatible_self _
      cover := fun _ => ⟨gwIsoFB_chart Φ, mem_singleton _, mem_univ _⟩ }

/-- The fibre `L(a) ⊂ F = ULift X₀`: `P_a(X₀)` in the universe of the base. -/
def gwIsoFB_LU (a : ℂ) : Submodule ℝ (ULift.{1} (Φ.X 0)) :=
  (gwIsoFB_L Φ a).comap
    (ContinuousLinearEquiv.ulift : ULift.{1} (Φ.X 0) ≃L[ℝ] Φ.X 0).toLinearEquiv.toLinearMap

lemma gwIsoFB_mem_LU {a : ℂ} {v : ULift.{1} (Φ.X 0)} :
    v ∈ gwIsoFB_LU Φ a ↔ v.down ∈ gwIsoFB_L Φ a := Iff.rfl

/-- `P_a(X₀) ≃L L(a)`. -/
def gwIsoFB_upCLE (a : ℂ) : gwIsoFB_L Φ a ≃L[ℝ] gwIsoFB_LU Φ a :=
  ContinuousLinearEquiv.equivOfInverse
    ((((ContinuousLinearEquiv.ulift.symm : Φ.X 0 ≃L[ℝ] ULift.{1} (Φ.X 0)) :
      Φ.X 0 →L[ℝ] ULift.{1} (Φ.X 0)).comp
      (gwIsoFB_L Φ a).subtypeL).codRestrict _ fun v => v.2)
    ((((ContinuousLinearEquiv.ulift : ULift.{1} (Φ.X 0) ≃L[ℝ] Φ.X 0) :
      ULift.{1} (Φ.X 0) →L[ℝ] Φ.X 0).comp
      (gwIsoFB_LU Φ a).subtypeL).codRestrict _ fun v => v.2)
    (fun _ => rfl) fun _ => rfl

/-- At the parameter `0` the fibre is all of `X₀`. -/
theorem gwIsoFB_L_zero : gwIsoFB_L Φ 0 = ⊤ :=
  eq_top_iff.2 fun ξ _ => (gwIsoFB_mem_L Φ).2 (Φ.zero ξ)

end BundleD

/-! ## 3. The action of `ℤ/2` -/

section Act

variable (Φ : GwIsoFormFam)

local notation "KD" => gwIsoFB_KD Φ
local notation "BD" => gwIsoFB_bundleD Φ
local notation "SW" => Φ.act

lemma gwIsoFB_act_mem_L (g : Multiplicative (ZMod 2)) {a : ℂ} {ξ : Φ.X 0}
    (h : ξ ∈ gwIsoFB_L Φ a) : SW g 0 ξ ∈ gwIsoFB_L Φ a := by
  rw [gwIsoFB_mem_L] at h ⊢
  rw [Φ.comm, h]

/-- `g ∗ (a, ξ) = (a, g ξ)` on `K_D`. -/
def gwIsoFB_actD (g : Multiplicative (ZMod 2)) (k : KD) : KD :=
  ⟨(k.1.1, SW g 0 k.1.2), by
    change Φ.P k.1.1.down.1 0 (SW g 0 k.1.2) = SW g 0 k.1.2
    rw [Φ.comm]
    exact congrArg (SW g 0) k.2⟩

lemma gwIsoFB_chart_mem : gwIsoFB_chart Φ ∈ (BD).atlas.charts := mem_singleton _

lemma gwIsoFB_mem_K_amb (g : Multiplicative (ZMod 2)) {z : (ScBanach.const ℂ) 0 × Φ.X 0}
    (hz : z ∈ gwIsoFB_R Φ '' (gwIsoFB_D Φ ×ˢ univ)) :
    (z.1, SW g 0 z.2) ∈ gwIsoFB_R Φ '' (gwIsoFB_D Φ ×ˢ univ) := by
  obtain ⟨h1, h2⟩ := (gwIsoFB_mem_K_iff Φ z).1 hz
  refine (gwIsoFB_mem_K_iff Φ _).2 ⟨h1, ?_⟩
  change Φ.P z.1 0 (SW g 0 z.2) = SW g 0 z.2
  rw [Φ.comm, h2]

lemma gwIsoFB_chart_symm {z : (ScBanach.const ℂ) 0 × Φ.X 0}
    (hz : z ∈ gwIsoFB_R Φ '' (gwIsoFB_D Φ ×ˢ univ)) :
    ((gwIsoFB_chartPE Φ).symm z).1 = (ULift.up ⟨z.1, ((gwIsoFB_mem_K_iff Φ z).1 hz).1⟩, z.2) := by
  classical
  change (if h : z.1 ∈ gwIsoFB_D Φ ∧ Φ.P z.1 0 z.2 = z.2 then
    (⟨(ULift.up ⟨z.1, h.1⟩, z.2), h.2⟩ : KD) else gwIsoFB_k0 Φ).1 = _
  rw [dif_pos ((gwIsoFB_mem_K_iff Φ z).1 hz)]

/-- `g ∗ ·` is sc-smooth on `K_D[0]`: in the chart it is `(a, ξ) ↦ (a, g ξ)`. -/
theorem gwIsoFB_isScSmoothMap_actD (g : Multiplicative (ZMod 2)) :
    (BD).toMPolyfold0.IsScSmoothMap (BD).toMPolyfold0 (gwIsoFB_actD Φ g) := by
  have hc := gwIsoFB_chart_mem Φ
  refine MPolyfold.isScSmoothMap_of_local fun k =>
    ⟨(gwIsoFB_chart Φ).toMChart (BD).continuous,
      (gwIsoFB_chart Φ).toMChart (BD).continuous, univ,
      (BD).isChart_toMChart hc, (BD).isChart_toMChart hc, isOpen_univ, mem_univ k,
      fun _ _ => mem_univ _, fun _ _ => mem_univ _, ?_⟩
  have himg : ((gwIsoFB_chart Φ).toMChart (BD).continuous) '' univ =
      gwIsoFB_R Φ '' (gwIsoFB_D Φ ×ˢ univ) :=
    ((gwIsoFB_chart Φ).toMChart (BD).continuous).image_source
  rw [himg]
  refine ((gwIsoFib_ambOp (SW g)).isScSmoothRetractMap ((gwIsoFB_chart Φ).isScRetract)
    (O₁ := gwIsoFB_R Φ '' (gwIsoFB_D Φ ×ˢ univ))
    fun z hz => gwIsoFB_mem_K_amb Φ g hz).congr fun z hz => ?_
  change (z.1, SW g 0 z.2) =
    (((gwIsoFB_actD Φ g ((gwIsoFB_chartPE Φ).symm z)).1.1.down.1,
      (gwIsoFB_actD Φ g ((gwIsoFB_chartPE Φ).symm z)).1.2))
  simp only [gwIsoFB_actD, gwIsoFB_chart_symm Φ hz]

/-- `g ∗ ·` maps `K_D[1]` into itself. -/
theorem gwIsoFB_mapsTo_oneSet_actD (g : Multiplicative (ZMod 2)) :
    MapsTo (gwIsoFB_actD Φ g) (BD).oneSet (BD).oneSet := by
  have hc := gwIsoFB_chart_mem Φ
  intro k hk
  rw [(BD).mem_oneSet_iff hc (mem_univ _)] at hk ⊢
  obtain ⟨w, hw⟩ := hk
  exact ⟨SW g 1 w, ((SW g).toBase_comm 1 w).trans (congrArg (SW g 0) hw)⟩

/-- `g ∗ ·` is sc-smooth on `K_D[1]`: in the chart `Φ[1]` it is `(a, ξ) ↦ (a, g ξ)` on
`ℂ ⊕ X¹`. -/
theorem gwIsoFB_isScSmoothMap_one_actD (g : Multiplicative (ZMod 2)) :
    (BD).toMPolyfold1.IsScSmoothMap (BD).toMPolyfold1
      (oneRestrict BD BD (gwIsoFB_actD Φ g) (gwIsoFB_mapsTo_oneSet_actD Φ g)) := by
  have hc := gwIsoFB_chart_mem Φ
  refine MPolyfold.isScSmoothMap_of_local fun y => ⟨oneChart hc y, oneChart hc
    (oneRestrict BD BD (gwIsoFB_actD Φ g) (gwIsoFB_mapsTo_oneSet_actD Φ g) y), univ,
    (BD).isChart_oneChart hc y, (BD).isChart_oneChart hc _, isOpen_univ, mem_univ y,
    fun _ _ => trivial, fun _ _ => trivial, ?_⟩
  have hsrc : (oneChart hc y).source = univ := eq_univ_of_forall fun _ => trivial
  have himg : (oneChart hc y) '' univ = strongShiftOne (gwIsoFB_chart Φ).K := by
    rw [← hsrc]; exact (oneChart hc y).image_source
  rw [himg]
  refine ((gwIsoFib_ambOp (SW g).shift).isScSmoothRetractMap
    ((gwIsoFB_chart Φ).isScRetract_one)
    (O₁ := strongShiftOne (gwIsoFB_chart Φ).K) fun z hz => ?_).congr fun z hz => ?_
  · change (z.1, Φ.X.toBase 1 (SW g 1 z.2)) ∈ gwIsoFB_R Φ '' (gwIsoFB_D Φ ×ˢ univ)
    rw [(SW g).toBase_comm]
    exact gwIsoFB_mem_K_amb Φ g hz
  · have hp := oneChart_symm_apply (B := BD) hc y hz
    change (z.1, SW g 1 z.2) = (gwIsoFB_chart Φ).liftOne
      (gwIsoFB_actD Φ g ((BD).oneVal ((oneChart hc y).symm z)))
    rw [hp]
    unfold StrongBundleChart.liftOne
    change (z.1, SW g 1 z.2) = ((gwIsoFB_actD Φ g
      ((gwIsoFB_chartPE Φ).symm (z.1, Φ.X.toBase 1 z.2))).1.1.down.1,
      Function.invFun (Φ.X.toBase 1) (gwIsoFB_actD Φ g
      ((gwIsoFB_chartPE Φ).symm (z.1, Φ.X.toBase 1 z.2))).1.2)
    have hs := gwIsoFB_chart_symm Φ (z := (z.1, Φ.X.toBase 1 z.2)) hz
    simp only [gwIsoFB_actD]
    rw [hs]
    refine Prod.ext rfl ?_
    change SW g 1 z.2 = Function.invFun (Φ.X.toBase 1) (SW g 0 (Φ.X.toBase 1 z.2))
    rw [← (SW g).toBase_comm, Function.leftInverse_invFun (Φ.X.toBase_injective 1)]

/-- The fibre map of `g ∗ ·` on `P_a(X)`. -/
def gwIsoFB_swL (g : Multiplicative (ZMod 2)) (a : ℂ) : gwIsoFB_L Φ a →ₗ[ℝ] gwIsoFB_L Φ a :=
  ((SW g 0).toLinearMap.comp (gwIsoFB_L Φ a).subtype).codRestrict _
    fun v => gwIsoFB_act_mem_L Φ g v.2

/-- **`ℤ/2` acts on `K_D` by strong bundle maps** covering the identity of `D`. -/
theorem gwIsoFB_isStrongBundleMap_act (g : Multiplicative (ZMod 2)) :
    (BD).IsStrongBundleMap BD id (gwIsoFB_actD Φ g) where
  covers _ := rfl
  fiber_linear x := by
    let e := (gwIsoFB_fibEquiv Φ x).linearEquiv ℝ
    have h : fiberRestrict (gwIsoFB_pD Φ) (gwIsoFB_pD Φ) id (gwIsoFB_actD Φ g) (fun _ => rfl) x =
        e.symm.toLinearMap.comp ((gwIsoFB_swL Φ g x.down.1).comp e.toLinearMap) := by
      funext v
      apply Subtype.ext; apply Subtype.ext
      exact Prod.ext v.2 rfl
    rw [h]; exact LinearMap.isLinear _
  isScSmoothMap := gwIsoFB_isScSmoothMap_actD Φ g
  mapsTo_oneSet := gwIsoFB_mapsTo_oneSet_actD Φ g
  isScSmoothMap_one := gwIsoFB_isScSmoothMap_one_actD Φ g

end Act

/-! ## 4. The pull-back to the core of the self-node family -/

section Core

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hF : gwIsoKI_Far A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ}
  (hβ : IsCutoff β) (Φ : GwIsoFormFam) (hr : gwIsoKP_a1 A hF ≤ Φ.r)

local notation "BD" => gwIsoFB_bundleD Φ
local notation "PD" => gwIsoFB_pD Φ
local notation "OO" => gwIsoLF_O S j hD hF hδ0 hβ
local notation "SE" => sectionSc A δ h0 hmono hD

/-- **The gluing parameter** `q = (a, v) ↦ a`, from the core `O` to the disc `D`. -/
def gwIsoFB_par (q : OO) : ULift.{1} (gwIsoFB_D Φ) :=
  ULift.up ⟨q.down.1.1, lt_of_lt_of_le q.down.2.1 hr⟩

local notation "PAR" => gwIsoFB_par S j hD hF hδ0 hβ Φ hr

/-- `q ↦ a` is sc-smooth: it is the restriction of `(a, v) ↦ a`. -/
theorem gwIsoFB_par_isScSmoothMap :
    (gwIsoLF_poly S j hD hF hδ0 hβ).IsScSmoothMap (gwIsoFB_PD Φ) PAR :=
  saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
    (((ScBanach.const ℂ).prodFstOp SE).isScSmooth (isScDomain_univ _)) (fun _ _ => trivial)
    fun _ _ => rfl

/-- **The total space** `K = {(q, (a, ξ)) : a = a(q), P_a ξ = ξ}` over the core. -/
abbrev gwIsoFB_K : Type 1 := pullbackSpace PD PAR

local notation "KK" => gwIsoFB_K S j hD hF hδ0 hβ Φ hr

instance gwIsoFB_paracompact_K : ParacompactSpace KK :=
  (BD).paracompactSpace_pullback (gwIsoLF_poly S j hD hF hδ0 hβ) PAR

/-- **The strong bundle `K → O`**: the pull-back of `K_D → D` along `q ↦ a(q)`; its fibre over
`q = (a, v)` is `P_a(X)`. -/
def gwIsoFB_B : StrongBundle (gwIsoLF_poly S j hD hF hδ0 hβ) (pullbackProj PD PAR) :=
  (BD).pullback (gwIsoFB_par_isScSmoothMap S j hD hF hδ0 hβ Φ hr)

/-- **`ℤ/2` on `K`**: `g ∗ (q, (a, ξ)) = (g ∗ q, (a, g ξ))`. -/
@[reducible] def gwIsoFB_mulAction : MulAction GwIsoUG KK :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  { smul := fun g k => ⟨(g • k.1.1, gwIsoFB_actD Φ g.down k.1.2), k.2⟩
    one_smul := fun _ => Subtype.ext (Prod.ext (one_smul _ _) (Subtype.ext (Prod.ext rfl
      (Φ.act_one _))))
    mul_smul := fun g h _ => Subtype.ext (Prod.ext (mul_smul _ _ _) (Subtype.ext (Prod.ext rfl
      (Φ.act_mul g.down h.down _)))) }

/-- **`ℤ/2` acts on `K` by strong bundle maps** covering its action on `O` (the universal
property of the pull-back, with `gwIsoFB_isStrongBundleMap_act`). -/
theorem gwIsoFB_isStrongBundleMap_smul (g : GwIsoUG) :
    letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
    letI := gwIsoFB_mulAction S j hD hF hδ0 hβ Φ hr
    (gwIsoFB_B S j hD hF hδ0 hβ Φ hr).IsStrongBundleMap (gwIsoFB_B S j hD hF hδ0 hβ Φ hr)
      (fun q => g • q) fun k : KK => g • k := by
  let _ := gwIsoLF_mulAction S j hD hF hδ0 hβ
  have hf := gwIsoFB_par_isScSmoothMap S j hD hF hδ0 hβ Φ hr
  have h1 := (BD).isStrongBundleMap_pullbackProj' hf
  have h2 := (gwIsoFB_isStrongBundleMap_act Φ g.down).comp h1
  have h3 : (gwIsoFB_B S j hD hF hδ0 hβ Φ hr).IsStrongBundleMap BD (PAR ∘ fun q => g • q)
      (gwIsoFB_actD Φ g.down ∘ pullbackProj' PD PAR) :=
    h2.congr_base (funext fun _ => rfl)
  exact isStrongBundleMap_pullbackPair BD hf (gwIsoLF_smooth_smul S j hD hF hδ0 hβ g) h3

/-- **The fibre of `K` over `q`** and `L(a(q)) ⊂ F`. -/
def gwIsoFB_fiber (q : OO) :
    (pullbackProj PD PAR ⁻¹' {q}) ≃L[ℝ] gwIsoFB_LU Φ q.down.1.1 :=
  (pullbackFiberCLE q).trans ((gwIsoFB_fibCLE Φ (PAR q)).trans (gwIsoFB_upCLE Φ q.down.1.1))

end Core

/-! ## 5. The bundle data and Theorem 1.10 -/

section Len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (Φ : GwIsoFormFam) (hr : gwIsoKP_a1 A hF ≤ Φ.r)

local notation "UC" => gwIsoLF_UC om S j hD hS hF hδ0 hδ hβ
local notation "HB" => gwIsoLF_UC_hasClassUniformizers om S j hD hS hF hδ0 hδ hβ
local notation "H313" => gwIsoLTC_theorem_3_13 om S j hD hS hF hδ0 hδ hβ
local notation "HCS" => gwIsoLRed_csClosed om S j hD hS hF hδ0 hδ hβ
local notation "HPF" => gwIsoLRed_pointFinite om S j hD hS hF hδ0 hδ hβ
local notation "TT" => gwIsoLRed_T om S j hD hS hF hδ0 hδ hβ
local notation "H322" => gwIsoLRed_theorem_3_22 om S j hD hS hF hδ0 hδ hβ (TT)
local notation "H16" => gwIsoLRed_theorem_1_6_sc om S j hD hS hF hδ0 hδ hβ (TT)
local notation "SZ" => gwPolyfoldConstruction (HB) (H313) (HCS) (HPF) (H322) (H16)

/-- The Banach space `F = ULift X₀`. -/
abbrev gwIsoFB_F : Type 1 := ULift.{1} (Φ.X 0)

/-- **The fibres and the action**: `L(q) = P_a(X₀)` for `q = (a, v)`, and `ℤ/2` acting on `F`
by `Φ.act`. -/
def gwIsoFB_rep : GwIsoBunRep (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).toUniformizer
    (gwIsoFB_F Φ) where
  L q := gwIsoFB_LU Φ q.down.1.1
  isClosed_L _ := (gwIsoFB_isClosed_L Φ _).preimage ContinuousLinearEquiv.ulift.continuous
  act g := ((ContinuousLinearEquiv.ulift.symm : Φ.X 0 ≃L[ℝ] gwIsoFB_F Φ) :
      Φ.X 0 →L[ℝ] gwIsoFB_F Φ).comp ((Φ.act g.down 0).comp
    ((ContinuousLinearEquiv.ulift : gwIsoFB_F Φ ≃L[ℝ] Φ.X 0) : gwIsoFB_F Φ →L[ℝ] Φ.X 0))
  act_one v := congrArg ULift.up (Φ.act_one v.down)
  act_mul g h v := congrArg ULift.up (Φ.act_mul g.down h.down v.down)
  act_mem g _ _ hv := gwIsoFB_act_mem_L Φ g.down hv

/-- **The bundle data of `GWMemoir.GwIsoBunGen` built from `Φ`**: the strong bundle `K → O`
with fibre `P_a(X₀)` over `q = (a, v)`, `ℤ/2` acting by `Φ.act`. -/
def gwIsoFB_data : GwIsoBunData (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).toUniformizer
    (gwIsoFB_F Φ) where
  rep := gwIsoFB_rep om S j hD hS hF hδ0 hδ hβ Φ
  K := gwIsoFB_K S j hD hF hδ0 hβ Φ hr
  p := pullbackProj (gwIsoFB_pD Φ) (gwIsoFB_par S j hD hF hδ0 hβ Φ hr)
  addK := pullbackFiber_addCommGroup (gwIsoFB_pD Φ) (gwIsoFB_par S j hD hF hδ0 hβ Φ hr)
  modK := pullbackFiber_module (gwIsoFB_pD Φ) (gwIsoFB_par S j hD hF hδ0 hβ Φ hr)
  B := gwIsoFB_B S j hD hF hδ0 hβ Φ hr
  actK := gwIsoFB_mulAction S j hD hF hδ0 hβ Φ hr
  p_smul _ _ := rfl
  isStrongBundleMap_smul := gwIsoFB_isStrongBundleMap_smul S j hD hF hδ0 hβ Φ hr
  fiber := gwIsoFB_fiber S j hD hF hδ0 hβ Φ hr
  fiber_smul _ _ := rfl

/-- Over the nodal parameter `a = 0` the fibre `L(q)` is all of `F`. -/
theorem gwIsoFB_rep_L_zero {q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O}
    (hq : q.down.1.1 = 0) : (gwIsoFB_rep om S j hD hS hF hδ0 hδ hβ Φ).L q = ⊤ := by
  change gwIsoFB_LU Φ q.down.1.1 = ⊤
  rw [hq]
  exact eq_top_iff.2 fun v _ => (gwIsoFB_mem_LU Φ).2 ((gwIsoFB_L_zero Φ).symm ▸ Submodule.mem_top)

/-- The generator of `ℤ/2` acts on `F` by `Φ.act`. -/
theorem gwIsoFB_rep_act (g : GwIsoUG) (v : gwIsoFB_F Φ) :
    (gwIsoFB_rep om S j hD hS hF hδ0 hδ hβ Φ).act g v = ULift.up (Φ.act g.down 0 v.down) := rfl

end Len

end GWMemoir
