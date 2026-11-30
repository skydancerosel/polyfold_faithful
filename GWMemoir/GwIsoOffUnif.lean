import GWMemoir.GwIsoOffDom
import GWMemoir.GwIsoFullUnif

/-!
# A second uniformizer near the self-node, centred at a glued torus

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.1, 3.6, 3.9
(pp. 61–67), Definition 3.11 and Proposition 3.12 (pp. 68–69), at a non-nodal stable map near
the self-node of `sphereNode`: the glued map `Ψ(a₀, v₀) = ⊕_{a₀} η_{v₀}` on the torus `S_{a₀}`,
`0 < |a₀| < a₁`, of the uniformizer `Ψ = gwIsoF_unif` over the full core, with `R v₀ = v₀`
(for instance the constant map, `v₀ = 0`).

**The choice.**  `S_{a₀}` with its marked point `e₀` is a stable torus, so `Σ = ∅` is a
stabilization (Definition 3.1); there are no nodes, so there is no gluing parameter; the
deformation parameter is the shape `b` of the torus, `|b| < 1/4`, with `(S_{a₀}, j(b))` the torus
`ℂ / (iℤ + (τ₀ + b)ℤ)` (`gwIsoO_dom`, `GWMemoir.GwIsoOffDom`).  The isotropy group is
`ℤ/2 = {1, R_{a₀}}`, acting by `g ∗ (b, v) = (b, g v)`: `R_{a₀}` is holomorphic for every `j(b)`,
so `g ∗ b = b`.

**The section space (scope of this file).**  The memoir's sections are `H³(S_{a₀}, u*TQ)`.
Here they are the core fibre `K_{a₀} = {v ∈ H^{3,δ₀}_c(S²) : π_{a₀} v = v}` of the sc-smooth
splicing of the self-node, read on `S_{a₀}` through the glued map `v ↦ ⊕_{a₀} η_v`, which is
injective there (`gwIsoF_eta_inj`).  `K_{a₀}` is an sc-smooth retract (the constant splicing
`gwIsoO_splicing`), so `O' = {(b, v) : |b| < 1/4, π_{a₀} v = v}` is an M-polyfold.  The map
`⊕_{a₀} : K_{a₀} → H³(S_{a₀})` is onto in the memoir (the splicing isomorphism of §2.4, with
the core and the gluing taken at the same length); this is not formalized here, so the
uniformizer covers the stable maps `(S_{a₀}, j(b), e₀, ⊕_{a₀} η_v)` and its names carry
`_partial`.

* `gwIsoO_stableMap`: the glued map `⊕_a η` is a stable map of class `(3, δ₀)` on
  `(S_a, j(b))` for every `b` (`gwIsoO_sobInvHloc`: the charts of `j(b)` differ from those of
  `S_a` by the real-linear map `gwIsoO_C`).
* `gwIsoO_splicing`: the sc-smooth splicing `(b, v) ↦ π_{a₀} v` over `|b| < 1/4`.
* `gwIsoO_Psi`: `Ψ'(b, v) = (S_{a₀}, j(b), e₀, ⊕_{a₀} η_v)`; **`gwIsoO_Psi_zero`**:
  `Ψ'(0, v) = Ψ(a₀, v)`, the objects of the two uniformizers agree on the fibre over `a₀`.
* `gwIsoO_morG_mul`, `gwIsoO_morG_one`, `gwIsoO_morG_inj`: the morphisms `Ψ'(g, (b, v)) = g_{a₀}`
  compose as in `ℤ/2 ⋉ O'`.
* **`gwIsoO_Psi_injective`**, **`gwIsoO_full_aux`**: `Ψ'` is injective on objects and full:
  `(S_{a₀}, j(b))` determines `b` (`gwIsoO_dom_eq`), its automorphisms are `1` and `R_{a₀}`
  (`gwIsoO_dom_aut`), and `⊕_{a₀} η_v` determines `v` on `K_{a₀}`.
* **`gwIsoO_unif_partial`**: the uniformizer `Ψ' : ℤ/2 ⋉ O' → gwIsoO_cat`;
  **`gwIsoO_unif_partial_isCentredAt`**: centred at `Ψ'(0, v₀) = Ψ(a₀, v₀)` for every `R`-invariant
  `v₀ ∈ K_{a₀}` (`gwIsoO_center_val`); `gwIsoO_isotropy_partial`: `ℤ/2 ≅ Aut(Ψ(a₀, v₀))`.

The transitions between `Ψ` and `Ψ'`, local and tangent faithfulness, and a witness for the
hypotheses are in `GWMemoir.GwIsoOffTrans`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The glued map on `(S_a, j(b))` -/

section Glued

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {β : ℝ → ℝ} {η : S2 → E} {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **`⊕_a η` is locally `H³` at every point of `gwIsoO_surf P`**, read in the charts of `T_P`:
these are the charts of `S_a` composed with the real-linear map `gwIsoO_C`. -/
theorem gwIsoO_sobInvHloc (hβ : IsCutoff β) (hη : GwIsoGSec η) (P : GwIsoTP)
    (x : (gwIsoO_surf ha0 ha P).S) :
    SobInvHloc 3 (fun x : (gwIsoO_surf ha0 ha P).S => gwIsoG_u β a η x) x := by
  set Q := gwIsoT_P a
  have hC := gwIsoO_contDiff_C P Q
  have hC' := gwIsoO_contDiff_C Q P
  have hc := (gwIsoG_sobInvAt_lift ha0 ha hβ hη
    (gwIsoO_C P Q (gwIsoT_E.symm (extChartAt 𝓘(ℝ, E2) x x)))).comp (L₁ := sobInv_LE2)
    (ψ := fun w => gwIsoO_C P Q (gwIsoT_E.symm w)) (φ := fun ζ => gwIsoT_E (gwIsoO_C Q P ζ)) rfl
    (Eventually.of_forall fun w =>
      ⟨(hC.comp gwIsoT_E.symm.toContinuousLinearEquiv.contDiff).contDiffAt, by
        simp only [gwIsoO_C_C, LinearIsometryEquiv.apply_symm_apply],
        ((gwIsoT_E.toContinuousLinearEquiv : ℂ →L[ℝ] E2).differentiable.comp
          (hC'.differentiable (by simp))).differentiableAt⟩)
  refine hc.congr (Eventually.of_forall fun w => ?_)
  change gwIsoG_u β a η ((gwIsoT_e ha0 ha).symm (gwIsoT_pi Q (gwIsoO_C P Q (gwIsoT_E.symm w)))) =
    gwIsoG_u β a η ((gwIsoT_e ha0 ha).symm (gwIsoT_pi P (gwIsoT_E.symm w)))
  rw [gwIsoO_pi_C]

theorem gwIsoO_continuous (hβ : IsCutoff β) (hη : GwIsoGSec η) (P : GwIsoTP) :
    Continuous (fun x : (gwIsoO_surf ha0 ha P).S => gwIsoG_u β a η x) :=
  continuous_iff_continuousAt.2 fun x => (gwIsoO_sobInvHloc ha0 ha hβ hη P x).continuousAt

/-- **The glued map `⊕_a η` as a stable map of class `(3, δ₀)` on `gwIsoO_surf P`**: continuous,
locally `H³` at every point, area zero, and the component is stable. -/
def gwIsoO_stableMap (om : SymplecticForm E E) (d : ℝ) (hβ : IsCutoff β) (hη : GwIsoGSec η)
    (P : GwIsoTP) : StableMap om 1 3 d where
  dom := gwIsoO_surf ha0 ha P
  u := gwIsoG_u β a η
  continuous := gwIsoO_continuous ha0 ha hβ hη P
  nodal p hp := absurd hp (Set.notMem_empty p)
  regular x _ := gwIsoG_isHlocNear _ (gwIsoO_sobInvHloc ha0 ha hβ hη P x)
  matching _ _ hz := absurd hz (Set.notMem_empty _)
  area_nonneg x := ((gwIsoO_surf ha0 ha P).area_eq_zero_of_C1 om
    (fun y => gwIsoG_contMDiffAt (gwIsoO_continuous ha0 ha hβ hη P)
      (gwIsoO_sobInvHloc ha0 ha hβ hη P y)) x).symm.le
  stable x h := absurd h (gwIsoO_surf_not_unstable ha0 ha P x)

/-- For the parameters of `S_a` it is the glued map `gwIsoG_stableMap` on `S_a`. -/
lemma gwIsoO_stableMap_self (om : SymplecticForm E E) (d : ℝ) (hβ : IsCutoff β)
    (hη : GwIsoGSec η) :
    gwIsoO_stableMap ha0 ha om d hβ hη (gwIsoT_P a) = gwIsoG_stableMap ha0 ha om d hβ hη := rfl

end Glued

/-! ## 2. The parameter space `O'` -/

section Splice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ} (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD

/-- The shape parameters `|b| < 1/4`. -/
def gwIsoO_ball : Set ((ScBanach.const ℂ) 0) := {b | ‖b‖ < 1 / 4}

lemma gwIsoO_ball_prod :
    gwIsoO_ball ×ˢ (univ : Set (SE 0)) = linFamU SE (1 / 4) := by
  ext p; simp [gwIsoO_ball, linFamU]

include hδ0 ha1 in
/-- `(b, v) ↦ π_{a₀} v` is sc-smooth on `{|b| < 1/4} ⊂ ℂ ⊕ H^{3,δ₀}_c`: it is the sc-smooth
`(a, v) ↦ π_a v` composed with `(b, v) ↦ (a₀, v)`. -/
theorem gwIsoO_proj_isScSmooth :
    IsScSmooth (linFamU SE (1 / 4)) fun p : (linFamDom SE) 0 =>
      gwIsoKS_proj S j hβ hF hD a₀ p.2 := by
  have hU : IsScDomain (linFamDom SE) (linFamU SE (1 / 4)) := isScDomain_linFamU
  have hV : IsScDomain (linFamDom SE) (linFamU SE (gwIsoKP_a1 A hF)) := isScDomain_linFamU
  have hpi := gwIsoKS_proj_isScSmooth S j hβ hF hD hδ0
  have hc : IsScSmooth (linFamU SE (1 / 4)) fun _ : (linFamDom SE) 0 =>
      (a₀ : (ScBanach.const ℂ) 0) :=
    IsScSmooth.of_contDiffOn_finiteDimensional hU contDiffOn_const
  have hsnd : IsScSmooth (linFamU SE (1 / 4)) fun p : (linFamDom SE) 0 => p.2 :=
    ((ScBanach.const ℂ).prodSndOp SE).isScSmooth hU
  have hpair := hc.scPair hU hsnd
  have hcomp := IsScSmooth.comp hU hV hpi hpair fun _ _ =>
    show ‖a₀‖ < gwIsoKP_a1 A hF from ha1
  exact hcomp

/-- **The splicing `O'`**: over `|b| < 1/4` the constant projection `π_{a₀}` of the sc-smooth
splicing of the self-node.  Its core is `{|b| < 1/4} × K_{a₀}`. -/
def gwIsoO_splicing : ScSplicing (ScBanach.const ℂ) SE univ where
  V := gwIsoO_ball
  proj _ := gwIsoKS_proj S j hβ hF hD a₀
  relOpen := ⟨isPartialQuadrant_univ _, gwIsoO_ball, isOpen_lt continuous_norm continuous_const,
    (inter_univ _).symm⟩
  idem _ _ := gwIsoKS_proj_idem S j hβ hF hD ha1
  isScSmooth := by
    rw [gwIsoO_ball_prod]
    exact gwIsoO_proj_isScSmooth S j hD hF hδ0 hβ ha1

theorem gwIsoO_isScRetract_core :
    IsScRetract ((ScBanach.const ℂ).prod SE) (univ ×ˢ univ)
      (gwIsoO_splicing S j hD hF hδ0 hβ ha1).core :=
  (gwIsoO_splicing S j hD hF hδ0 hβ ha1).isScRetract_core

local notation "KO" => ScSplicing.core (gwIsoO_splicing S j hD hF hδ0 hβ ha1)
local notation "KK" => ScSplicing.core (gwIsoKS_splicing S j hβ hF hD hδ0)

/-- A point `(b, v)` of `O'` gives the point `(a₀, v)` of the core of the self-node. -/
lemma gwIsoO_memK (q : KO) : ((a₀, q.1.2) : ℂ × SE 0) ∈ KK := ⟨ha1, q.2.2⟩

/-- `g ∗ (b, v) = (b, g v)` on `O'`. -/
def gwIsoO_act (g : Multiplicative (ZMod 2)) (q : KO) : KO :=
  ⟨(q.1.1, gwIso_actG A S δ h0 hmono g 0 q.1.2), q.2.1, by
    exact (gwIsoKS_actG_proj S j hβ hF hD g a₀ q.1.2).trans
      (congrArg (gwIso_actG A S δ h0 hmono g 0) q.2.2)⟩

end Splice

/-! ## 3. The objects and the morphisms -/

section Obj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KO" => ScSplicing.core (gwIsoO_splicing S j hD hF hδ0 hβ ha1)
local notation "ha" => gwIsoKP_a1_half hF ha1

/-- **`(S_{a₀}, j_P, e₀, ⊕_{a₀} η_v)`**, `v ∈ SE₀`. -/
def gwIsoO_obj (P : GwIsoTP) (x : SE 0) : StableMap om 1 3 (δ 0) :=
  gwIsoO_stableMap ha0 (ha) om (δ 0) hβ (gwIsoG_sec_eta hD hS x) P

/-- For the parameters of `S_{a₀}` it is `Ψ(a₀, v) = gwIsoG_obj`. -/
lemma gwIsoO_obj_self (x : SE 0) :
    gwIsoO_obj om hD hS hF hβ ha0 ha1 (gwIsoT_P a₀) x = gwIsoG_obj om hD hS hβ ha0 (ha) x := rfl

/-- **`Ψ'(b, v) = (S_{a₀}, j(b), e₀, ⊕_{a₀} η_v)`** for `(b, v) ∈ O'`. -/
def gwIsoO_Psi (q : KO) : StableMap om 1 3 (δ 0) :=
  gwIsoO_obj om hD hS hF hβ ha0 ha1 (gwIsoO_P a₀ q.1.1) q.1.2

local notation "PO" => gwIsoO_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ACT" => gwIsoO_act S j hD hF hδ0 hβ ha1

/-- **`Ψ'(0, v) = Ψ(a₀, v)`**: on the fibre over `a₀` the two uniformizers have the same
objects. -/
theorem gwIsoO_Psi_zero (q : KO) (h : q.1.1 = 0) :
    PO q = gwIsoF_Psi om S j hD hS hF hδ0 hδ hβ
      ⟨(a₀, q.1.2), gwIsoO_memK S j hD hF hδ0 hβ ha1 q⟩ := by
  rw [gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a₀, q.1.2), _⟩) ha0]
  unfold gwIsoO_Psi
  rw [h, gwIsoO_P_zero]
  rfl

/-- **`g_{a₀} : Ψ'(b, v) → Ψ'(b, g v)`**, `R_{a₀}` for `g = R`. -/
def gwIsoO_iso (P : GwIsoTP) (g : Multiplicative (ZMod 2)) (x : SE 0) :
    StableMap.Iso (gwIsoO_obj om hD hS hF hβ ha0 ha1 P x)
      (gwIsoO_obj om hD hS hF hβ ha0 ha1 P (gwIso_actG A S δ h0 hmono g 0 x)) :=
  ⟨gwIsoO_dIso ha0 (ha) P g, fun y =>
    (congrArg (gwIsoG_u β a₀ (gwIsoU_eta hD (gwIso_actG A S δ h0 hmono g 0 x)))
      (gwIsoO_dIso_apply ha0 (ha) P g y)).trans
      ((gwIsoG_obj_act S hD hβ ha0 (ha) g x _).trans
        (congrArg (gwIsoG_u β a₀ (gwIsoU_eta hD x)) (gwIsoG_dIso_invol ha0 (ha) g y)))⟩

/-- **The morphism `Ψ'(g, q) : Ψ'(q) → Ψ'(g ∗ q)`.** -/
def gwIsoO_morG (g : Multiplicative (ZMod 2)) (q : KO) : GWMor om 1 3 (δ 0) :=
  ⟨_, _, gwIsoO_iso om S hD hS hF hβ ha0 ha1 (gwIsoO_P a₀ q.1.1) g q.1.2⟩

local notation "MG" => gwIsoO_morG om S j hD hS hF hδ0 hβ ha0 ha1

lemma gwIsoO_morG_src (g : Multiplicative (ZMod 2)) (q : KO) : (MG g q).1 = PO q := rfl

lemma gwIsoO_morG_tgt (g : Multiplicative (ZMod 2)) (q : KO) : (MG g q).2.1 = PO (ACT g q) := rfl

/-- **`Ψ'(g h, q) = Ψ'(g, h ∗ q) ∘ Ψ'(h, q)`.** -/
theorem gwIsoO_morG_mul (g h : Multiplicative (ZMod 2)) (q : KO) :
    MG (g * h) q = GWMor.comp (MG g (ACT h q)) (MG h q) := by
  refine Eq.trans ?_ (GWMor.comp_mk (gwIsoO_iso om S hD hS hF hβ ha0 ha1 (gwIsoO_P a₀ q.1.1) g
    (gwIso_actG A S δ h0 hmono h 0 q.1.2))
    (gwIsoO_iso om S hD hS hF hβ ha0 ha1 (gwIsoO_P a₀ q.1.1) h q.1.2)).symm
  refine gwIsoF_sigma_eq _ _ (congrArg (gwIsoO_obj om hD hS hF hβ ha0 ha1 (gwIsoO_P a₀ q.1.1))
    (gwIso_actG_mul A S δ h0 hmono g h 0 q.1.2)) fun z => heq_of_eq ?_
  change (gwIsoO_dIso ha0 (ha) _ (g * h)).φ z =
    (gwIsoO_dIso ha0 (ha) _ g).φ ((gwIsoO_dIso ha0 (ha) _ h).φ z)
  refine (gwIsoO_dIso_apply ha0 (ha) _ (g * h) z).trans ?_
  refine (gwIsoG_dIso_mul ha0 (ha) g h z).trans ?_
  refine Eq.trans ?_ (gwIsoO_dIso_apply ha0 (ha) (gwIsoO_P a₀ q.1.1) g _).symm
  exact congrArg (gwIsoT_dIso ha0 (ha) g).φ
    (gwIsoO_dIso_apply ha0 (ha) (gwIsoO_P a₀ q.1.1) h z).symm

/-- **`Ψ'(1, q)` is the identity of `Ψ'(q)`.** -/
theorem gwIsoO_morG_one (q : KO) :
    MG 1 q = ⟨PO q, PO q, StableMap.Iso.refl (PO q)⟩ := by
  refine gwIsoF_sigma_eq _ _ (congrArg (gwIsoO_obj om hD hS hF hβ ha0 ha1 (gwIsoO_P a₀ q.1.1))
    (gwIso_actG_one A S δ h0 hmono 0 q.1.2)) fun z => heq_of_eq ?_
  change (gwIsoO_dIso ha0 (ha) _ 1).φ z = z
  exact (gwIsoO_dIso_apply ha0 (ha) _ 1 z).trans (gwIsoG_dIso_one ha0 (ha) z)

/-- Equal morphisms `Ψ'(g, q) = Ψ'(g', q)` have `g = g'`. -/
theorem gwIsoO_morG_inj {g g' : Multiplicative (ZMod 2)} {q : KO} (h : MG g q = MG g' q) :
    g = g' := by
  refine gwIsoF_dIso_inj ha0 (ha) fun y => ?_
  have e := eq_of_heq (gwIsoF_sigma_heq h y)
  change (gwIsoO_dIso ha0 (ha) (gwIsoO_P a₀ q.1.1) g).φ y =
    (gwIsoO_dIso ha0 (ha) (gwIsoO_P a₀ q.1.1) g').φ y at e
  exact (gwIsoO_dIso_apply ha0 (ha) (gwIsoO_P a₀ q.1.1) g y).symm.trans
    (e.trans (gwIsoO_dIso_apply ha0 (ha) (gwIsoO_P a₀ q.1.1) g' y))

/-- Finitely many isomorphisms between the domains of two objects `Ψ'(q)`, `Ψ'(q')`. -/
lemma gwIsoO_finite_dom (q q' : KO) : Finite ((PO q).dom.Iso (PO q').dom) :=
  gwIsoO_dom_finite ha0 (ha) q.2.1 q'.2.1

/-- The objects: the stable maps `Ψ'(q)`, `q ∈ O'`. -/
def gwIsoO_Ob : Set (StableMap om 1 3 (δ 0)) := range PO

lemma gwIsoO_Ob_finite : ∀ α ∈ gwIsoO_Ob om S j hD hS hF hδ0 hβ ha0 ha1,
    ∀ β ∈ gwIsoO_Ob om S j hD hS hF hδ0 hβ ha0 ha1, Finite (StableMap.Iso α β) := by
  rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩
  have := gwIsoO_finite_dom om S j hD hS hF hδ0 hβ ha0 ha1 q q'
  exact Finite.of_injective (β := (PO q).dom.Iso (PO q').dom)
    (fun f : StableMap.Iso (PO q) (PO q') => f.φ)
    fun f f' h => StableMap.Iso.ext fun y =>
      congrArg (fun φ : (PO q).dom.Iso (PO q').dom => φ.φ y) h

/-- **The full subcategory of the stable maps `Ψ'(b, v)`.** -/
abbrev gwIsoO_cat : GroupoidalCategory.{1} :=
  gwSub (gwIsoO_Ob om S j hD hS hF hδ0 hβ ha0 ha1) (gwIsoO_Ob_finite om S j hD hS hF hδ0 hβ ha0 ha1)

def gwIsoO_objC (q : KO) : (gwIsoO_cat om S j hD hS hF hδ0 hβ ha0 ha1).Obj := ⟨PO q, q, rfl⟩

def gwIsoO_morC (g : Multiplicative (ZMod 2)) (q : KO) :
    (gwIsoO_cat om S j hD hS hF hδ0 hβ ha0 ha1).Mor :=
  ⟨MG g q, ⟨q, (gwIsoO_morG_src om S j hD hS hF hδ0 hβ ha0 ha1 g q).symm⟩,
    ⟨ACT g q, (gwIsoO_morG_tgt om S j hD hS hF hδ0 hβ ha0 ha1 g q).symm⟩⟩

/-- **`Ψ'` is injective on objects**: `(S_{a₀}, j(b))` determines `b` and `⊕_{a₀} η_v`
determines `v` on `K_{a₀}`. -/
theorem gwIsoO_Psi_injective : Injective PO := by
  rintro ⟨⟨b, v⟩, hq⟩ ⟨⟨b', v'⟩, hq'⟩ h
  have hb : b = b' := gwIsoO_dom_eq ha0 (ha) hq.1 hq'.1
    (gwIsoF_iso_of_eq (congrArg StableMap.dom h)).some
  subst hb
  have hu : gwIsoG_u β a₀ (gwIsoU_eta hD v) = gwIsoG_u β a₀ (gwIsoU_eta hD v') :=
    eq_of_heq (congr_arg_heq StableMap.u h)
  exact Subtype.ext (Prod.ext rfl (gwIsoF_eta_inj S hβ hD hS hF hδ0 ha0
    (j := j) ⟨ha1, hq.2⟩ ⟨ha1, hq'.2⟩ hu))

/-- **Every isomorphism `Ψ'(q) → Ψ'(q')` is `Ψ'(g, q)` for some `g ∈ ℤ/2`, with
`q' = g ∗ q`** (Proposition 3.12 for `Ψ'`). -/
theorem gwIsoO_full_aux (q q' : KO) {α α' : StableMap om 1 3 (δ 0)} (f : StableMap.Iso α α')
    (hα : α = PO q) (hα' : α' = PO q') :
    ∃ g : Multiplicative (ZMod 2), ACT g q = q' ∧ MG g q = ⟨α, α', f⟩ := by
  obtain ⟨⟨b, v⟩, hq⟩ := q
  obtain ⟨⟨b', v'⟩, hq'⟩ := q'
  subst hα hα'
  have hb : b = b' := gwIsoO_dom_eq ha0 (ha) hq.1 hq'.1 f.φ
  subst hb
  have hcomm : ∀ y, gwIsoG_u β a₀ (gwIsoU_eta hD v') (f.φ.φ y) =
      gwIsoG_u β a₀ (gwIsoU_eta hD v) y := f.comm
  obtain ⟨g, hg⟩ : ∃ g : Multiplicative (ZMod 2),
      ∀ y, f.φ.φ y = (gwIsoT_dIso ha0 (ha) g).φ y := by
    rcases gwIsoO_dom_aut ha0 (ha) hq.1 f.φ with h | h
    · exact ⟨1, fun y => (congrArg (fun φ => NodalSurface.Iso.φ φ y) h).trans
        (gwIsoG_dIso_one ha0 (ha) y).symm⟩
    · exact ⟨Multiplicative.ofAdd 1, fun y => (congrArg (fun φ => NodalSurface.Iso.φ φ y) h).trans
        ((gwIsoO_Rn_apply ha0 (ha) _ y).trans (gwIsoG_dIso_of_one ha0 (ha) rfl y).symm)⟩
  have hx : gwIso_actG A S δ h0 hmono g 0 v = v' := by
    refine gwIsoF_eta_inj S hβ hD hS hF hδ0 ha0 (j := j)
      (gwIsoG_core_act S j hD hF hδ0 hβ g (p := (a₀, v)) ⟨ha1, hq.2⟩) ⟨ha1, hq'.2⟩
      (funext fun y => ?_)
    exact (gwIsoG_obj_act S hD hβ ha0 (ha) g v y).trans ((hcomm _).symm.trans
      (congrArg (gwIsoG_u β a₀ (gwIsoU_eta hD v'))
        ((hg _).trans (gwIsoG_dIso_invol ha0 (ha) g y))))
  refine ⟨g, Subtype.ext (Prod.ext rfl hx), ?_⟩
  exact gwIsoF_sigma_eq _ _ (congrArg (gwIsoO_obj om hD hS hF hβ ha0 ha1 (gwIsoO_P a₀ b)) hx)
    fun z => heq_of_eq ((gwIsoO_dIso_apply ha0 (ha) _ g z).trans (hg z).symm)

end Obj

/-! ## 4. The uniformizer -/

section Unif

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KO" => ScSplicing.core (gwIsoO_splicing S j hD hF hδ0 hβ ha1)
local notation "PO" => gwIsoO_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ACT" => gwIsoO_act S j hD hF hδ0 hβ ha1
local notation "MG" => gwIsoO_morG om S j hD hS hF hδ0 hβ ha0 ha1
local notation "CO" => gwIsoO_cat om S j hD hS hF hδ0 hβ ha0 ha1

/-- `O'` on `ULift`. -/
abbrev gwIsoO_O : Type 1 := ULift.{1} KO

/-- The point `(0, 0)` of `O'`. -/
def gwIsoO_o0 : KO :=
  ⟨(0, 0), by
    change ‖(0 : ℂ)‖ < 1 / 4 ∧ gwIsoKS_proj S j hβ hF hD a₀ 0 = 0
    exact ⟨by rw [norm_zero]; norm_num, map_zero _⟩⟩

/-- **`O'` as an M-polyfold**: the sc-smooth retract `gwIsoO_isScRetract_core`. -/
abbrev gwIsoO_poly : MPolyfold (gwIsoO_O S j hD hF hδ0 hβ ha1) :=
  saUPolyR (gwIsoO_isScRetract_core S j hD hF hδ0 hβ ha1) (gwIsoO_o0 S j hD hF hδ0 hβ ha1)

/-- **The action of `ℤ/2` on `O'`**, `g ∗ (b, v) = (b, g v)` (Definition 3.11). -/
@[reducible] def gwIsoO_mulAction : MulAction GwIsoUG (gwIsoO_O S j hD hF hδ0 hβ ha1) where
  smul g x := ULift.up (ACT g.down x.down)
  one_smul x := ULift.ext _ _ (Subtype.ext (Prod.ext rfl
    (gwIso_actG_one A S δ h0 hmono 0 x.down.1.2)))
  mul_smul g h x := ULift.ext _ _ (Subtype.ext (Prod.ext rfl
    (gwIso_actG_mul A S δ h0 hmono g.down h.down 0 x.down.1.2)))

/-- Every `g ∈ ℤ/2` acts by an sc-smooth map of `O'`. -/
theorem gwIsoO_smooth_smul (g : GwIsoUG) :
    letI := gwIsoO_mulAction S j hD hF hδ0 hβ ha1
    (gwIsoO_poly S j hD hF hδ0 hβ ha1).IsScSmoothMap (gwIsoO_poly S j hD hF hδ0 hβ ha1)
      fun y => g • y :=
  saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
    (gwIsoF_act_isScSmooth S hD g.down) (fun _ _ => trivial) fun _ _ => rfl

/-- **The functor `Ψ' : ℤ/2 ⋉ O' → gwIsoO_cat`.** -/
def gwIsoO_functor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation GwIsoUG (gwIsoO_O S j hD hF hδ0 hβ ha1) _
      (gwIsoO_mulAction S j hD hF hδ0 hβ ha1)) (CO).toGroupoidStr :=
  letI := gwIsoO_mulAction S j hD hF hδ0 hβ ha1
  { obj x := gwIsoO_objC om S j hD hS hF hδ0 hβ ha0 ha1 x.down
    mor p := gwIsoO_morC om S j hD hS hF hδ0 hβ ha0 ha1 p.1.down p.2.down
    src_mor p := Subtype.ext (gwIsoO_morG_src om S j hD hS hF hδ0 hβ ha0 ha1 p.1.down p.2.down)
    tgt_mor p := Subtype.ext (gwIsoO_morG_tgt om S j hD hS hF hδ0 hβ ha0 ha1 p.1.down p.2.down)
    mor_comp := by
      rintro ⟨g, x⟩ ⟨h, y⟩ (e : x = h • y)
      subst e
      change gwIsoO_morC om S j hD hS hF hδ0 hβ ha0 ha1 (g * h).down y.down =
        (CO).toGroupoidStr.comp (gwIsoO_morC om S j hD hS hF hδ0 hβ ha0 ha1 g.down
          (ACT h.down y.down)) (gwIsoO_morC om S j hD hS hF hδ0 hβ ha0 ha1 h.down y.down)
      refine Subtype.ext ((gwIsoU_fullSub_comp
        (Ob := gwIsoO_Ob om S j hD hS hF hδ0 hβ ha0 ha1) _ _
        ((gwIsoO_morG_src om S j hD hS hF hδ0 hβ ha0 ha1 _ _).trans
          (gwIsoO_morG_tgt om S j hD hS hF hδ0 hβ ha0 ha1 _ _).symm)).trans ?_).symm
      exact (gwIsoO_morG_mul om S j hD hS hF hδ0 hβ ha0 ha1 g.down h.down y.down).symm
    mor_unit x := Subtype.ext (gwIsoO_morG_one om S j hD hS hF hδ0 hβ ha0 ha1 x.down) }

/-- **The uniformizer `Ψ'` at the glued torus `S_{a₀}`** (Definition 3.9 with `Σ = ∅`, the shape
`b` as deformation parameter; Proposition 3.12): `O' = {(b, v) : |b| < 1/4, π_{a₀} v = v}`,
`G = ℤ/2` acting by `g ∗ (b, v) = (b, g v)` through sc-smooth maps,
`Ψ'(b, v) = (S_{a₀}, j(b), e₀, ⊕_{a₀} η_v)`, `Ψ'(g, (b, v)) = g_{a₀}`; injective on objects,
full and faithful.  The sections are those of `K_{a₀}`, read through `⊕_{a₀}`. -/
def gwIsoO_unif_partial : (CO).Uniformizer where
  O := gwIsoO_O S j hD hF hδ0 hβ ha1
  P := gwIsoO_poly S j hD hF hδ0 hβ ha1
  G := GwIsoUG
  act := gwIsoO_mulAction S j hD hF hδ0 hβ ha1
  smooth_smul := gwIsoO_smooth_smul S j hD hF hδ0 hβ ha1
  functor := gwIsoO_functor om S j hD hS hF hδ0 hβ ha0 ha1
  injective_obj x x' h := ULift.ext _ _
    (gwIsoO_Psi_injective om S j hD hS hF hδ0 hβ ha0 ha1 (congrArg Subtype.val h))
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    obtain ⟨⟨α, α', f⟩, hm⟩ := φ
    obtain ⟨g, hx, hf⟩ := gwIsoO_full_aux om S j hD hS hF hδ0 hβ ha0 ha1 x.down x'.down f
      (congrArg Subtype.val hs) (congrArg Subtype.val ht)
    exact ⟨(ULift.up g, x), rfl, ULift.ext _ _ hx, Subtype.ext hf⟩
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ he => ?_
    obtain ⟨g, x⟩ := p
    obtain ⟨g', x'⟩ := p'
    change x = x' at hs
    subst hs
    exact Prod.ext (ULift.ext _ _ (gwIsoO_morG_inj om S j hD hS hF hδ0 hβ ha0 ha1
      (congrArg Subtype.val he))) rfl

theorem gwIsoO_unif_partial_obj (x : (gwIsoO_unif_partial om S j hD hS hF hδ0 hβ ha0 ha1).O) :
    ((gwIsoO_unif_partial om S j hD hS hF hδ0 hβ ha0 ha1).obj x).1 = PO x.down := rfl

/-- The point `(0, v₀)` of `O'`, for `v₀ ∈ K_{a₀}`. -/
def gwIsoO_pt (v₀ : SE 0) (hv₀ : gwIsoKS_proj S j hβ hF hD a₀ v₀ = v₀) : KO :=
  ⟨(0, v₀), by
    change ‖(0 : ℂ)‖ < 1 / 4 ∧ _
    exact ⟨by rw [norm_zero]; norm_num, hv₀⟩⟩

/-- The object `Ψ'(0, v₀)` of `gwIsoO_cat`. -/
def gwIsoO_center (v₀ : SE 0) (hv₀ : gwIsoKS_proj S j hβ hF hD a₀ v₀ = v₀) : (CO).Obj :=
  gwIsoO_objC om S j hD hS hF hδ0 hβ ha0 ha1 (gwIsoO_pt S j hD hF hδ0 hβ ha1 v₀ hv₀)

/-- **The centre is `Ψ(a₀, v₀)`**, the object of the uniformizer `Ψ` over the full core at
`(a₀, v₀)`. -/
theorem gwIsoO_center_val (v₀ : SE 0) (hv₀ : gwIsoKS_proj S j hβ hF hD a₀ v₀ = v₀) :
    (gwIsoO_center om S j hD hS hF hδ0 hβ ha0 ha1 v₀ hv₀).1 =
      gwIsoF_Psi om S j hD hS hF hδ0 hδ hβ ⟨(a₀, v₀), ha1, hv₀⟩ :=
  gwIsoO_Psi_zero om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ rfl

/-- `(0, v₀)` is invariant under `ℤ/2` when `R v₀ = v₀`. -/
theorem gwIsoO_pt_invariant (v₀ : SE 0) (hv₀ : gwIsoKS_proj S j hβ hF hD a₀ v₀ = v₀)
    (hR : gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v₀ = v₀) :
    (gwIsoO_unif_partial om S j hD hS hF hδ0 hβ ha0 ha1).FixesPoint
      (ULift.up (gwIsoO_pt S j hD hF hδ0 hβ ha1 v₀ hv₀)) := fun g => by
  refine ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_))
  change gwIso_actG A S δ h0 hmono g.down 0 v₀ = v₀
  rcases gwIsoU_toAdd g.down with hg | hg
  · have : g.down = 1 := Multiplicative.toAdd.injective hg
    rw [this]
    exact gwIso_actG_one A S δ h0 hmono 0 v₀
  · have : g.down = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hg
    rw [this]
    exact hR

/-- **`Ψ'` is centred at `Ψ(a₀, v₀)`** for every `v₀ ∈ K_{a₀}` with `R v₀ = v₀` (Definition
19.1.2): `(0, v₀)` is invariant under `ℤ/2`. -/
theorem gwIsoO_unif_partial_isCentredAt (v₀ : SE 0)
    (hv₀ : gwIsoKS_proj S j hβ hF hD a₀ v₀ = v₀)
    (hR : gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v₀ = v₀) :
    (gwIsoO_unif_partial om S j hD hS hF hδ0 hβ ha0 ha1).IsCentredAt
      (gwIsoO_center om S j hD hS hF hδ0 hβ ha0 ha1 v₀ hv₀) :=
  ⟨ULift.up (gwIsoO_pt S j hD hF hδ0 hβ ha1 v₀ hv₀), rfl,
    gwIsoO_pt_invariant om S j hD hS hF hδ0 hβ ha0 ha1 v₀ hv₀ hR⟩

/-- `v₀ = 0` qualifies: the constant map `Ψ(a₀, 0)`. -/
lemma gwIsoO_zero_invariant :
    gwIsoKS_proj S j hβ hF hD a₀ 0 = 0 ∧
      gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 (0 : SE 0) = 0 :=
  ⟨map_zero _, map_zero _⟩

/-- **The isotropy group**: for `R v₀ = v₀`, `ℤ/2 ≅ Aut(Ψ(a₀, v₀))` in `gwIsoO_cat`,
`g ↦ Ψ'(g, (0, v₀))` (fullness and faithfulness). -/
def gwIsoO_isotropy_partial (v₀ : SE 0) (hv₀ : gwIsoKS_proj S j hβ hF hD a₀ v₀ = v₀)
    (hR : gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v₀ = v₀) :
    GwIsoUG ≃* (CO).toGroupoidStr.Isotropy
      ((gwIsoO_unif_partial om S j hD hS hF hδ0 hβ ha0 ha1).obj
        (ULift.up (gwIsoO_pt S j hD hF hδ0 hβ ha1 v₀ hv₀))) :=
  (gwIsoO_unif_partial om S j hD hS hF hδ0 hβ ha0 ha1).isotropyEquiv
    (gwIsoO_pt_invariant om S j hD hS hF hδ0 hβ ha0 ha1 v₀ hv₀ hR)

theorem gwIsoO_unif_partial_surjective (α : (CO).Obj) :
    ∃ x : (gwIsoO_unif_partial om S j hD hS hF hδ0 hβ ha0 ha1).O,
      (gwIsoO_unif_partial om S j hD hS hF hδ0 hβ ha0 ha1).obj x = α := by
  obtain ⟨_, q, rfl⟩ := α
  exact ⟨ULift.up q, rfl⟩

/-- **The uniformizer construction** `F(α) = {Ψ'}` on `gwIsoO_cat`. -/
def gwIsoO_UC_partial : (CO).UniformizerConstruction where
  F _ := {gwIsoO_unif_partial om S j hD hS hF hδ0 hβ ha0 ha1}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    exact gwIsoO_unif_partial_surjective om S j hD hS hF hδ0 hβ ha0 ha1 α

theorem gwIsoO_UC_partial_hasClassUniformizers :
    (gwIsoO_UC_partial om S j hD hS hF hδ0 hβ ha0 ha1).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

end Unif

end GWMemoir
