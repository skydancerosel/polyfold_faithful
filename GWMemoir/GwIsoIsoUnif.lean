import GWMemoir.GwIsoIsoCore
import GWMemoir.GwIsoOffTrans
import GWMemoir.GwIsoLenFaith

/-!
# The uniformizer at a glued torus, with all `H³` maps on the torus as sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.1, 3.6, 3.9
(pp. 61–67), Definition 3.11 and Proposition 3.12 (pp. 68–69), at the glued map
`⊕_{a₀} η_{v₀}` on the torus `S_{a₀}`, `0 < |a₀| < a₁`, near the self-node of `sphereNode`.

The uniformizer `Ψ'` of `GWMemoir.GwIsoOffUnif` reads its sections through the core of the
splicing at the length `φ(|a₀|)`, while the gluing `⊕_{a₀}` is taken at the length
`φ(|a₀|) + 2`.  Here the core is the one at the length `φ(|a₀|) + 2`
(`gwIsoLS_splicing`, `GWMemoir.GwIsoLenSplice`), and then `v ↦ ⊕_{a₀} η_v` is a linear
bijection from the core fibre onto all maps `S_{a₀} → E` which are locally `H³`
(`gwIsoIC_equiv`, `GWMemoir.GwIsoIsoCore`): the sections of the uniformizer are the memoir's
`H³(S_{a₀}, u*TQ)`.

* `gwIsoIU_splicing`: the sc-smooth splicing `(b, v) ↦ π_{a₀} v` over `|b| < 1/4`, with
  `π_{a₀}` the projection at the length `φ(|a₀|) + 2`; its core
  `O'' = {(b, v) : |b| < 1/4, π_{a₀} v = v}` is an M-polyfold.
* `gwIsoIU_Psi`: `Ψ''(b, v) = (S_{a₀}, j(b), e₀, ⊕_{a₀} η_v)`; **`gwIsoIU_Psi_zero`**:
  `Ψ''(0, v) = Ψ(a₀, v)` for the uniformizer `Ψ = gwIsoLF_unif` over the same core.
* **`gwIsoO_unif`**: the uniformizer `Ψ'' : ℤ/2 ⋉ O'' → gwIsoIU_cat`, injective on objects,
  full and faithful; **`gwIsoO_unif_isCentredAt`**, `gwIsoO_isotropy`, `gwIsoO_UC`.
* **`gwIsoO_unif_sections`**: for every `|b| < 1/4` and every map `w : S_{a₀} → E` which is
  locally `H³` there is exactly one point `x` of `O''` over `b` with `Ψ''(x) = (S_{a₀}, j(b),
  e₀, w)`; `gwIsoIU_fibre_iff`: the fibre of `O''` over `b` is the core fibre `gwIsoIC_fib`,
  which `gwIsoIC_equiv` identifies linearly with the `H³` maps on `S_{a₀}`.
* `gwIsoIU_witness`: an atlas, weights, a neck and `a₀ ≠ 0` with all the hypotheses, for which
  `Ψ''` is centred at `Ψ''(0, 0)` and `ℤ/2` moves a point of `O''`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The parameter space `O''` -/

section Splice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ} (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD

include hδ0 ha1 in
/-- `(b, v) ↦ π_{a₀} v` is sc-smooth on `{|b| < 1/4} ⊂ ℂ ⊕ H^{3,δ₀}_c`, with `π_{a₀}` the
projection at the length `φ(|a₀|) + 2`. -/
theorem gwIsoIU_proj_isScSmooth :
    IsScSmooth (linFamU SE (1 / 4)) fun p : (linFamDom SE) 0 =>
      gwIsoLS_proj S j hβ hF hD a₀ p.2 := by
  have hU : IsScDomain (linFamDom SE) (linFamU SE (1 / 4)) := isScDomain_linFamU
  have hV : IsScDomain (linFamDom SE) (linFamU SE (gwIsoKP_a1 A hF)) := isScDomain_linFamU
  have hpi := gwIsoLS_proj_isScSmooth S j hβ hF hD hδ0
  have hc : IsScSmooth (linFamU SE (1 / 4)) fun _ : (linFamDom SE) 0 =>
      (a₀ : (ScBanach.const ℂ) 0) :=
    IsScSmooth.of_contDiffOn_finiteDimensional hU contDiffOn_const
  have hsnd : IsScSmooth (linFamU SE (1 / 4)) fun p : (linFamDom SE) 0 => p.2 :=
    ((ScBanach.const ℂ).prodSndOp SE).isScSmooth hU
  have hpair := hc.scPair hU hsnd
  have hcomp := IsScSmooth.comp hU hV hpi hpair fun _ _ =>
    show ‖a₀‖ < gwIsoKP_a1 A hF from ha1
  exact hcomp

/-- **The splicing `O''`**: over `|b| < 1/4` the constant projection `π_{a₀}` of the
sc-smooth splicing of the self-node at the length `φ(|a₀|) + 2`. -/
def gwIsoIU_splicing : ScSplicing (ScBanach.const ℂ) SE univ where
  V := gwIsoO_ball
  proj _ := gwIsoLS_proj S j hβ hF hD a₀
  relOpen := ⟨isPartialQuadrant_univ _, gwIsoO_ball, isOpen_lt continuous_norm continuous_const,
    (inter_univ _).symm⟩
  idem _ _ := gwIsoLS_proj_idem S j hβ hF hD ha1
  isScSmooth := by
    rw [gwIsoO_ball_prod]
    exact gwIsoIU_proj_isScSmooth S j hD hF hδ0 hβ ha1

theorem gwIsoIU_isScRetract_core :
    IsScRetract ((ScBanach.const ℂ).prod SE) (univ ×ˢ univ)
      (gwIsoIU_splicing S j hD hF hδ0 hβ ha1).core :=
  (gwIsoIU_splicing S j hD hF hδ0 hβ ha1).isScRetract_core

local notation "KO" => ScSplicing.core (gwIsoIU_splicing S j hD hF hδ0 hβ ha1)
local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)

/-- A point `(b, v)` of `O''` gives the point `(a₀, v)` of the core at the length
`φ(|a₀|) + 2`. -/
lemma gwIsoIU_memK (q : KO) : ((a₀, q.1.2) : ℂ × SE 0) ∈ KK := ⟨ha1, q.2.2⟩

/-- **The fibre of `O''` over `b`** is the core fibre `gwIsoIC_fib` over `a₀`. -/
lemma gwIsoIU_fibre_iff (b : ℂ) (v : SE 0) :
    ((b, v) : (ScBanach.const ℂ) 0 × SE 0) ∈ (gwIsoIU_splicing S j hD hF hδ0 hβ ha1).core ↔
      ‖b‖ < 1 / 4 ∧ v ∈ gwIsoIC_fib S j hD hF hβ (a := a₀) :=
  and_congr Iff.rfl (gwIsoIC_mem_fib S j hD hF hβ v).symm

/-- `g ∗ (b, v) = (b, g v)` on `O''`. -/
def gwIsoIU_act (g : Multiplicative (ZMod 2)) (q : KO) : KO :=
  ⟨(q.1.1, gwIso_actG A S δ h0 hmono g 0 q.1.2), q.2.1,
    (gwIsoLS_actG_proj S j hβ hF hD g a₀ q.1.2).trans
      (congrArg (gwIso_actG A S δ h0 hmono g 0) q.2.2)⟩

end Splice

/-! ## 2. The objects and the morphisms -/

section Obj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KO" => ScSplicing.core (gwIsoIU_splicing S j hD hF hδ0 hβ ha1)
local notation "ha" => gwIsoKP_a1_half hF ha1

/-- **`Ψ''(b, v) = (S_{a₀}, j(b), e₀, ⊕_{a₀} η_v)`** for `(b, v) ∈ O''`. -/
def gwIsoIU_Psi (q : KO) : StableMap om 1 3 (δ 0) :=
  gwIsoO_obj om hD hS hF hβ ha0 ha1 (gwIsoO_P a₀ q.1.1) q.1.2

local notation "PO" => gwIsoIU_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ACT" => gwIsoIU_act S j hD hF hδ0 hβ ha1

/-- **`Ψ''(0, v) = Ψ(a₀, v)`** for the uniformizer `Ψ = gwIsoLF_unif` over the core at the
length `φ(|a|) + 2`: on the fibre over `a₀` the two uniformizers have the same objects. -/
theorem gwIsoIU_Psi_zero (q : KO) (h : q.1.1 = 0) :
    PO q = gwIsoLF_Psi om S j hD hS hF hδ0 hδ hβ
      ⟨(a₀, q.1.2), gwIsoIU_memK S j hD hF hδ0 hβ ha1 q⟩ := by
  rw [gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a₀, q.1.2), _⟩) ha0]
  unfold gwIsoIU_Psi
  rw [h, gwIsoO_P_zero]
  rfl

/-- **The morphism `Ψ''(g, q) : Ψ''(q) → Ψ''(g ∗ q)`**, `R_{a₀}` for `g = R`. -/
def gwIsoIU_morG (g : Multiplicative (ZMod 2)) (q : KO) : GWMor om 1 3 (δ 0) :=
  ⟨_, _, gwIsoO_iso om S hD hS hF hβ ha0 ha1 (gwIsoO_P a₀ q.1.1) g q.1.2⟩

local notation "MG" => gwIsoIU_morG om S j hD hS hF hδ0 hβ ha0 ha1

lemma gwIsoIU_morG_src (g : Multiplicative (ZMod 2)) (q : KO) : (MG g q).1 = PO q := rfl

lemma gwIsoIU_morG_tgt (g : Multiplicative (ZMod 2)) (q : KO) :
    (MG g q).2.1 = PO (ACT g q) := rfl

/-- **`Ψ''(g h, q) = Ψ''(g, h ∗ q) ∘ Ψ''(h, q)`.** -/
theorem gwIsoIU_morG_mul (g h : Multiplicative (ZMod 2)) (q : KO) :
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

/-- **`Ψ''(1, q)` is the identity of `Ψ''(q)`.** -/
theorem gwIsoIU_morG_one (q : KO) :
    MG 1 q = ⟨PO q, PO q, StableMap.Iso.refl (PO q)⟩ := by
  refine gwIsoF_sigma_eq _ _ (congrArg (gwIsoO_obj om hD hS hF hβ ha0 ha1 (gwIsoO_P a₀ q.1.1))
    (gwIso_actG_one A S δ h0 hmono 0 q.1.2)) fun z => heq_of_eq ?_
  change (gwIsoO_dIso ha0 (ha) _ 1).φ z = z
  exact (gwIsoO_dIso_apply ha0 (ha) _ 1 z).trans (gwIsoG_dIso_one ha0 (ha) z)

/-- Equal morphisms `Ψ''(g, q) = Ψ''(g', q)` have `g = g'`. -/
theorem gwIsoIU_morG_inj {g g' : Multiplicative (ZMod 2)} {q : KO} (h : MG g q = MG g' q) :
    g = g' := by
  refine gwIsoF_dIso_inj ha0 (ha) fun y => ?_
  have e := eq_of_heq (gwIsoF_sigma_heq h y)
  change (gwIsoO_dIso ha0 (ha) (gwIsoO_P a₀ q.1.1) g).φ y =
    (gwIsoO_dIso ha0 (ha) (gwIsoO_P a₀ q.1.1) g').φ y at e
  exact (gwIsoO_dIso_apply ha0 (ha) (gwIsoO_P a₀ q.1.1) g y).symm.trans
    (e.trans (gwIsoO_dIso_apply ha0 (ha) (gwIsoO_P a₀ q.1.1) g' y))

/-- The objects: the stable maps `Ψ''(q)`, `q ∈ O''`. -/
def gwIsoIU_Ob : Set (StableMap om 1 3 (δ 0)) := range PO

lemma gwIsoIU_Ob_finite : ∀ α ∈ gwIsoIU_Ob om S j hD hS hF hδ0 hβ ha0 ha1,
    ∀ β ∈ gwIsoIU_Ob om S j hD hS hF hδ0 hβ ha0 ha1, Finite (StableMap.Iso α β) := by
  rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩
  have : Finite ((PO q).dom.Iso (PO q').dom) := gwIsoO_dom_finite ha0 (ha) q.2.1 q'.2.1
  exact Finite.of_injective (β := (PO q).dom.Iso (PO q').dom)
    (fun f : StableMap.Iso (PO q) (PO q') => f.φ)
    fun f f' h => StableMap.Iso.ext fun y =>
      congrArg (fun φ : (PO q).dom.Iso (PO q').dom => φ.φ y) h

/-- **The full subcategory of the stable maps `Ψ''(b, v)`.** -/
abbrev gwIsoIU_cat : GroupoidalCategory.{1} :=
  gwSub (gwIsoIU_Ob om S j hD hS hF hδ0 hβ ha0 ha1)
    (gwIsoIU_Ob_finite om S j hD hS hF hδ0 hβ ha0 ha1)

def gwIsoIU_objC (q : KO) : (gwIsoIU_cat om S j hD hS hF hδ0 hβ ha0 ha1).Obj := ⟨PO q, q, rfl⟩

def gwIsoIU_morC (g : Multiplicative (ZMod 2)) (q : KO) :
    (gwIsoIU_cat om S j hD hS hF hδ0 hβ ha0 ha1).Mor :=
  ⟨MG g q, ⟨q, (gwIsoIU_morG_src om S j hD hS hF hδ0 hβ ha0 ha1 g q).symm⟩,
    ⟨ACT g q, (gwIsoIU_morG_tgt om S j hD hS hF hδ0 hβ ha0 ha1 g q).symm⟩⟩

include hδ0 in
/-- **`Ψ''` is injective on objects**: `(S_{a₀}, j(b))` determines `b` and `⊕_{a₀} η_v`
determines `v` on the core fibre (`gwIsoLI_eta_inj`). -/
theorem gwIsoIU_Psi_injective : Injective PO := by
  rintro ⟨⟨b, v⟩, hq⟩ ⟨⟨b', v'⟩, hq'⟩ h
  have hb : b = b' := gwIsoO_dom_eq ha0 (ha) hq.1 hq'.1
    (gwIsoF_iso_of_eq (congrArg StableMap.dom h)).some
  subst hb
  have hu : gwIsoG_u β a₀ (gwIsoU_eta hD v) = gwIsoG_u β a₀ (gwIsoU_eta hD v') :=
    eq_of_heq (congr_arg_heq StableMap.u h)
  exact Subtype.ext (Prod.ext rfl (gwIsoLI_eta_inj S hβ hD hS hF hδ0 ha0
    (j := j) ⟨ha1, hq.2⟩ ⟨ha1, hq'.2⟩ hu))

/-- **Every isomorphism `Ψ''(q) → Ψ''(q')` is `Ψ''(g, q)` for some `g ∈ ℤ/2`, with
`q' = g ∗ q`** (Proposition 3.12 for `Ψ''`). -/
theorem gwIsoIU_full_aux (q q' : KO) {α α' : StableMap om 1 3 (δ 0)} (f : StableMap.Iso α α')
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
    refine gwIsoLI_eta_inj S hβ hD hS hF hδ0 ha0 (j := j)
      (gwIsoLG_core_act S j hD hF hδ0 hβ g (p := (a₀, v)) ⟨ha1, hq.2⟩) ⟨ha1, hq'.2⟩
      (funext fun y => ?_)
    exact (gwIsoG_obj_act S hD hβ ha0 (ha) g v y).trans ((hcomm _).symm.trans
      (congrArg (gwIsoG_u β a₀ (gwIsoU_eta hD v'))
        ((hg _).trans (gwIsoG_dIso_invol ha0 (ha) g y))))
  refine ⟨g, Subtype.ext (Prod.ext rfl hx), ?_⟩
  exact gwIsoF_sigma_eq _ _ (congrArg (gwIsoO_obj om hD hS hF hβ ha0 ha1 (gwIsoO_P a₀ b)) hx)
    fun z => heq_of_eq ((gwIsoO_dIso_apply ha0 (ha) _ g z).trans (hg z).symm)

end Obj

/-! ## 3. The uniformizer -/

section Unif

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KO" => ScSplicing.core (gwIsoIU_splicing S j hD hF hδ0 hβ ha1)
local notation "PO" => gwIsoIU_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ACT" => gwIsoIU_act S j hD hF hδ0 hβ ha1
local notation "MG" => gwIsoIU_morG om S j hD hS hF hδ0 hβ ha0 ha1
local notation "CO" => gwIsoIU_cat om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ha" => gwIsoKP_a1_half hF ha1

/-- `O''` on `ULift`. -/
abbrev gwIsoIU_O : Type 1 := ULift.{1} KO

/-- The point `(0, 0)` of `O''`. -/
def gwIsoIU_o0 : KO :=
  ⟨(0, 0), by
    change ‖(0 : ℂ)‖ < 1 / 4 ∧ gwIsoLS_proj S j hβ hF hD a₀ 0 = 0
    exact ⟨by rw [norm_zero]; norm_num, map_zero _⟩⟩

/-- **`O''` as an M-polyfold**: the sc-smooth retract `gwIsoIU_isScRetract_core`. -/
abbrev gwIsoIU_poly : MPolyfold (gwIsoIU_O S j hD hF hδ0 hβ ha1) :=
  saUPolyR (gwIsoIU_isScRetract_core S j hD hF hδ0 hβ ha1) (gwIsoIU_o0 S j hD hF hδ0 hβ ha1)

/-- **The action of `ℤ/2` on `O''`**, `g ∗ (b, v) = (b, g v)` (Definition 3.11). -/
@[reducible] def gwIsoIU_mulAction : MulAction GwIsoUG (gwIsoIU_O S j hD hF hδ0 hβ ha1) where
  smul g x := ULift.up (ACT g.down x.down)
  one_smul x := ULift.ext _ _ (Subtype.ext (Prod.ext rfl
    (gwIso_actG_one A S δ h0 hmono 0 x.down.1.2)))
  mul_smul g h x := ULift.ext _ _ (Subtype.ext (Prod.ext rfl
    (gwIso_actG_mul A S δ h0 hmono g.down h.down 0 x.down.1.2)))

/-- Every `g ∈ ℤ/2` acts by an sc-smooth map of `O''`. -/
theorem gwIsoIU_smooth_smul (g : GwIsoUG) :
    letI := gwIsoIU_mulAction S j hD hF hδ0 hβ ha1
    (gwIsoIU_poly S j hD hF hδ0 hβ ha1).IsScSmoothMap (gwIsoIU_poly S j hD hF hδ0 hβ ha1)
      fun y => g • y :=
  saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
    (gwIsoF_act_isScSmooth S hD g.down) (fun _ _ => trivial) fun _ _ => rfl

/-- **The functor `Ψ'' : ℤ/2 ⋉ O'' → gwIsoIU_cat`.** -/
def gwIsoIU_functor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation GwIsoUG (gwIsoIU_O S j hD hF hδ0 hβ ha1) _
      (gwIsoIU_mulAction S j hD hF hδ0 hβ ha1)) (CO).toGroupoidStr :=
  letI := gwIsoIU_mulAction S j hD hF hδ0 hβ ha1
  { obj x := gwIsoIU_objC om S j hD hS hF hδ0 hβ ha0 ha1 x.down
    mor p := gwIsoIU_morC om S j hD hS hF hδ0 hβ ha0 ha1 p.1.down p.2.down
    src_mor p := Subtype.ext (gwIsoIU_morG_src om S j hD hS hF hδ0 hβ ha0 ha1 p.1.down p.2.down)
    tgt_mor p := Subtype.ext (gwIsoIU_morG_tgt om S j hD hS hF hδ0 hβ ha0 ha1 p.1.down p.2.down)
    mor_comp := by
      rintro ⟨g, x⟩ ⟨h, y⟩ (e : x = h • y)
      subst e
      change gwIsoIU_morC om S j hD hS hF hδ0 hβ ha0 ha1 (g * h).down y.down =
        (CO).toGroupoidStr.comp (gwIsoIU_morC om S j hD hS hF hδ0 hβ ha0 ha1 g.down
          (ACT h.down y.down)) (gwIsoIU_morC om S j hD hS hF hδ0 hβ ha0 ha1 h.down y.down)
      refine Subtype.ext ((gwIsoU_fullSub_comp
        (Ob := gwIsoIU_Ob om S j hD hS hF hδ0 hβ ha0 ha1) _ _
        ((gwIsoIU_morG_src om S j hD hS hF hδ0 hβ ha0 ha1 _ _).trans
          (gwIsoIU_morG_tgt om S j hD hS hF hδ0 hβ ha0 ha1 _ _).symm)).trans ?_).symm
      exact (gwIsoIU_morG_mul om S j hD hS hF hδ0 hβ ha0 ha1 g.down h.down y.down).symm
    mor_unit x := Subtype.ext (gwIsoIU_morG_one om S j hD hS hF hδ0 hβ ha0 ha1 x.down) }

/-- **The uniformizer `Ψ''` at the glued torus `S_{a₀}`** (Definition 3.9 with `Σ = ∅`, the
shape `b` as deformation parameter; Proposition 3.12):
`O'' = {(b, v) : |b| < 1/4, π_{a₀} v = v}` with `π_{a₀}` at the length `φ(|a₀|) + 2`,
`G = ℤ/2` acting by `g ∗ (b, v) = (b, g v)` through sc-smooth maps,
`Ψ''(b, v) = (S_{a₀}, j(b), e₀, ⊕_{a₀} η_v)`, `Ψ''(g, (b, v)) = g_{a₀}`; injective on objects,
full and faithful.  Through `⊕_{a₀}` its sections over each `b` are all the maps
`S_{a₀} → E` which are locally `H³` (`gwIsoO_unif_sections`). -/
def gwIsoO_unif : (CO).Uniformizer where
  O := gwIsoIU_O S j hD hF hδ0 hβ ha1
  P := gwIsoIU_poly S j hD hF hδ0 hβ ha1
  G := GwIsoUG
  act := gwIsoIU_mulAction S j hD hF hδ0 hβ ha1
  smooth_smul := gwIsoIU_smooth_smul S j hD hF hδ0 hβ ha1
  functor := gwIsoIU_functor om S j hD hS hF hδ0 hβ ha0 ha1
  injective_obj x x' h := ULift.ext _ _
    (gwIsoIU_Psi_injective om S j hD hS hF hδ0 hβ ha0 ha1 (congrArg Subtype.val h))
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    obtain ⟨⟨α, α', f⟩, hm⟩ := φ
    obtain ⟨g, hx, hf⟩ := gwIsoIU_full_aux om S j hD hS hF hδ0 hβ ha0 ha1 x.down x'.down f
      (congrArg Subtype.val hs) (congrArg Subtype.val ht)
    exact ⟨(ULift.up g, x), rfl, ULift.ext _ _ hx, Subtype.ext hf⟩
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ he => ?_
    obtain ⟨g, x⟩ := p
    obtain ⟨g', x'⟩ := p'
    change x = x' at hs
    subst hs
    exact Prod.ext (ULift.ext _ _ (gwIsoIU_morG_inj om S j hD hS hF hδ0 hβ ha0 ha1
      (congrArg Subtype.val he))) rfl

theorem gwIsoO_unif_obj (x : (gwIsoO_unif om S j hD hS hF hδ0 hβ ha0 ha1).O) :
    ((gwIsoO_unif om S j hD hS hF hδ0 hβ ha0 ha1).obj x).1 = PO x.down := rfl

/-- **The sections of `Ψ''` are all the `H³` maps on the torus** (the splicing isomorphism of
§2.4, `gwIsoIC_equiv`): for every `|b| < 1/4` and every map `w : S_{a₀} → E` which is locally
`H³` at every point of `S_{a₀}` there is exactly one point `x = (b, v)` of `O''` over `b` whose
object `Ψ''(x) = (S_{a₀}, j(b), e₀, ⊕_{a₀} η_v)` carries the map `w`. -/
theorem gwIsoO_unif_sections (b : ℂ) (hb : ‖b‖ < 1 / 4) (w : (gwIsoT_surf ha0 (ha)).S → E)
    (hw : ∀ x, SobInvHloc 3 w x) :
    ∃! x : (gwIsoO_unif om S j hD hS hF hδ0 hβ ha0 ha1).O, (x.down.1.1 : ℂ) = b ∧
      ∀ y : gwIsoT_Sa a₀, ((gwIsoO_unif om S j hD hS hF hδ0 hβ ha0 ha1).obj x).1.u y = w y := by
  obtain ⟨v, hv, hvw⟩ := gwIsoIC_exists S j hD hS hF hδ0 hβ ha0 ha1 w hw
  refine ⟨ULift.up ⟨(b, v), hb, hv.2⟩, ⟨rfl, hvw⟩, ?_⟩
  rintro ⟨⟨⟨b', v'⟩, hq'⟩⟩ ⟨hb', hw'⟩
  change b' = b at hb'
  subst hb'
  have hu : gwIsoG_u β a₀ (gwIsoU_eta hD v') = gwIsoG_u β a₀ (gwIsoU_eta hD v) :=
    funext fun y => (hw' y).trans (hvw y).symm
  exact ULift.ext _ _ (Subtype.ext (Prod.ext rfl (gwIsoLI_eta_inj S hβ hD hS hF hδ0 ha0
    (j := j) ⟨ha1, hq'.2⟩ hv hu)))

/-- The point `(0, v₀)` of `O''`, for `v₀` in the core fibre over `a₀`. -/
def gwIsoIU_pt (v₀ : SE 0) (hv₀ : gwIsoLS_proj S j hβ hF hD a₀ v₀ = v₀) : KO :=
  ⟨(0, v₀), by
    change ‖(0 : ℂ)‖ < 1 / 4 ∧ _
    exact ⟨by rw [norm_zero]; norm_num, hv₀⟩⟩

/-- The object `Ψ''(0, v₀)` of `gwIsoIU_cat`. -/
def gwIsoIU_center (v₀ : SE 0) (hv₀ : gwIsoLS_proj S j hβ hF hD a₀ v₀ = v₀) : (CO).Obj :=
  gwIsoIU_objC om S j hD hS hF hδ0 hβ ha0 ha1 (gwIsoIU_pt S j hD hF hδ0 hβ ha1 v₀ hv₀)

/-- **The centre is `Ψ(a₀, v₀)`**, the object of the uniformizer `Ψ = gwIsoLF_unif` at
`(a₀, v₀)`. -/
theorem gwIsoIU_center_val (v₀ : SE 0) (hv₀ : gwIsoLS_proj S j hβ hF hD a₀ v₀ = v₀) :
    (gwIsoIU_center om S j hD hS hF hδ0 hβ ha0 ha1 v₀ hv₀).1 =
      gwIsoLF_Psi om S j hD hS hF hδ0 hδ hβ ⟨(a₀, v₀), ha1, hv₀⟩ :=
  gwIsoIU_Psi_zero om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ rfl

/-- `(0, v₀)` is invariant under `ℤ/2` when `R v₀ = v₀`. -/
theorem gwIsoIU_pt_invariant (v₀ : SE 0) (hv₀ : gwIsoLS_proj S j hβ hF hD a₀ v₀ = v₀)
    (hR : gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v₀ = v₀) :
    (gwIsoO_unif om S j hD hS hF hδ0 hβ ha0 ha1).FixesPoint
      (ULift.up (gwIsoIU_pt S j hD hF hδ0 hβ ha1 v₀ hv₀)) := fun g => by
  refine ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_))
  change gwIso_actG A S δ h0 hmono g.down 0 v₀ = v₀
  rcases gwIsoU_toAdd g.down with hg | hg
  · have : g.down = 1 := Multiplicative.toAdd.injective hg
    rw [this]
    exact gwIso_actG_one A S δ h0 hmono 0 v₀
  · have : g.down = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hg
    rw [this]
    exact hR

/-- **`Ψ''` is centred at `Ψ(a₀, v₀)`** for every `v₀` in the core fibre with `R v₀ = v₀`
(Definition 19.1.2): `(0, v₀)` is invariant under `ℤ/2`. -/
theorem gwIsoO_unif_isCentredAt (v₀ : SE 0) (hv₀ : gwIsoLS_proj S j hβ hF hD a₀ v₀ = v₀)
    (hR : gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v₀ = v₀) :
    (gwIsoO_unif om S j hD hS hF hδ0 hβ ha0 ha1).IsCentredAt
      (gwIsoIU_center om S j hD hS hF hδ0 hβ ha0 ha1 v₀ hv₀) :=
  ⟨ULift.up (gwIsoIU_pt S j hD hF hδ0 hβ ha1 v₀ hv₀), rfl,
    gwIsoIU_pt_invariant om S j hD hS hF hδ0 hβ ha0 ha1 v₀ hv₀ hR⟩

/-- `v₀ = 0` qualifies: the constant map `Ψ(a₀, 0)`. -/
lemma gwIsoIU_zero_invariant :
    gwIsoLS_proj S j hβ hF hD a₀ 0 = 0 ∧
      gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 (0 : SE 0) = 0 :=
  ⟨map_zero _, map_zero _⟩

/-- **The isotropy group**: for `R v₀ = v₀`, `ℤ/2 ≅ Aut(Ψ(a₀, v₀))` in `gwIsoIU_cat`,
`g ↦ Ψ''(g, (0, v₀))` (fullness and faithfulness). -/
def gwIsoO_isotropy (v₀ : SE 0) (hv₀ : gwIsoLS_proj S j hβ hF hD a₀ v₀ = v₀)
    (hR : gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v₀ = v₀) :
    GwIsoUG ≃* (CO).toGroupoidStr.Isotropy
      ((gwIsoO_unif om S j hD hS hF hδ0 hβ ha0 ha1).obj
        (ULift.up (gwIsoIU_pt S j hD hF hδ0 hβ ha1 v₀ hv₀))) :=
  (gwIsoO_unif om S j hD hS hF hδ0 hβ ha0 ha1).isotropyEquiv
    (gwIsoIU_pt_invariant om S j hD hS hF hδ0 hβ ha0 ha1 v₀ hv₀ hR)

theorem gwIsoO_unif_surjective (α : (CO).Obj) :
    ∃ x : (gwIsoO_unif om S j hD hS hF hδ0 hβ ha0 ha1).O,
      (gwIsoO_unif om S j hD hS hF hδ0 hβ ha0 ha1).obj x = α := by
  obtain ⟨_, q, rfl⟩ := α
  exact ⟨ULift.up q, rfl⟩

/-- **The uniformizer construction** `F(α) = {Ψ''}` on `gwIsoIU_cat`. -/
def gwIsoO_UC : (CO).UniformizerConstruction where
  F _ := {gwIsoO_unif om S j hD hS hF hδ0 hβ ha0 ha1}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    exact gwIsoO_unif_surjective om S j hD hS hF hδ0 hβ ha0 ha1 α

theorem gwIsoO_UC_hasClassUniformizers :
    (gwIsoO_UC om S j hD hS hF hδ0 hβ ha0 ha1).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

end Unif

/-! ## 4. Witness -/

section Witness

/-- **Witness for `Ψ''`**: for every `E ≠ 0`, every symplectic form `ω` and every cut-off `β`
there are an atlas with an `R`-symmetry, stereographic neck charts and `gwIsoKI_Far`, a neck
`j`, weights `δ_m = π - 1/(m+2)` with the density of the smooth sections, and `a₀ ≠ 0` with
`|a₀| < a₁`, such that `Ψ''` is centred at `Ψ''(0, 0) = Ψ(a₀, 0)`, `ℤ/2` moves a point of `O''`,
and the constant map `0` on `S_{a₀}` is the map of exactly one object over `b = 0`. -/
theorem gwIsoIU_witness {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ}
    (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      (gwIsoIU_center om S j hD hS hF nodeWeights_spec.1 hβ ha0 ha1 0 (map_zero _)).1 =
          gwIsoLF_Psi om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
            ⟨(a₀, 0), ha1, map_zero _⟩ ∧
        (gwIsoO_unif om S j hD hS hF nodeWeights_spec.1 hβ ha0 ha1).IsCentredAt
          (gwIsoIU_center om S j hD hS hF nodeWeights_spec.1 hβ ha0 ha1 0 (map_zero _)) ∧
        (∃ (g : (gwIsoO_unif om S j hD hS hF nodeWeights_spec.1 hβ ha0 ha1).G)
          (q : (gwIsoO_unif om S j hD hS hF nodeWeights_spec.1 hβ ha0 ha1).O),
          g ≠ 1 ∧ g • q ≠ q) ∧
        ∃! x : (gwIsoO_unif om S j hD hS hF nodeWeights_spec.1 hβ ha0 ha1).O,
          (x.down.1.1 : ℂ) = 0 ∧ ∀ y : gwIsoT_Sa a₀,
            ((gwIsoO_unif om S j hD hS hF nodeWeights_spec.1 hβ ha0 ha1).obj x).1.u y = 0 := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  have hD := gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS
  have hδ := nodeWeights_spec.2.2 0
  have hδ0 := nodeWeights_spec.1
  have ha1 := gwIsoKP_a1_pos (A := A) hF
  set a : ℂ := ((gwIsoKP_a1 A hF / 2 : ℝ) : ℂ)
  have hna : ‖a‖ = gwIsoKP_a1 A hF / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlt : ‖a‖ < gwIsoKP_a1 A hF := by rw [hna]; linarith
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at hna; linarith
  obtain ⟨w, hwm, hwK⟩ := gwIsoLF_exists_moved S j hD hS hF hδ0 hδ hβ
  refine ⟨A, S, j, hD, hS, hF, a, ha0, hlt,
    gwIsoIU_center_val om S j hD hS hF hδ0 hδ hβ ha0 hlt 0 (map_zero _),
    gwIsoO_unif_isCentredAt om S j hD hS hF hδ0 hβ ha0 hlt 0 (map_zero _) (map_zero _),
    ⟨ULift.up (Multiplicative.ofAdd 1),
      ULift.up (gwIsoIU_pt S j hD hF hδ0 hβ hlt w (hwK a hlt).2),
      fun h => gwIso_one_ne_zero (congrArg (fun g : GwIsoUG => Multiplicative.toAdd g.down) h),
      fun h => hwm ?_⟩,
    gwIsoO_unif_sections om S j hD hS hF hδ0 hβ ha0 hlt 0 (by rw [norm_zero]; norm_num)
      (fun _ => 0) (gwIsoIC_H3 E (gwIsoT_surf ha0 (gwIsoKP_a1_half hF hlt)).S).zero_mem⟩
  exact congrArg (fun p : gwIsoIU_O S j hD hF hδ0 hβ hlt => p.down.1.2) h

end Witness

end GWMemoir
