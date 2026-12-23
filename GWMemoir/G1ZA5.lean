import GWMemoir.G1ZA4
import GWMemoir.GwIsoFormThm

/-!
# The transition from the node chart to the torus chart for the bundle of the forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (the bundle `W`,
p. 7) and §3.1, at the self-node of `sphereNode` along `u ≡ 0` into `Q = E`, read through the 2021
book, Definitions 2.6.1–2.6.2.

`X` is the fibre of the forms (levels `H^{2+m,δ_m}`), `Π_a` the family of projections
`gwIsoFI_proj`, `X_a = Π_a(X)` the fibre of the node chart over `(a, v)`; `a_*` is the reference
value of the torus chart (`c` below).

* **`g1za_core_iff`**: for `0 < |a| < a₁`, `Π_a ξ = ξ` if and only if `⊖̂_a f(ξ) = 0`.
* `g1za_fib_isScSubspace`, `g1za_XK`, **`g1za_iso`**: `X_a` is an sc-Banach space, and
  `(⊕̂_c)⁻¹ ∘ ⊕̂_a : X_a → X_c` is an sc-isomorphism, for all `0 < |a|, |c| < a₁`; so it is an
  isomorphism on every bi-level `(m, i)` of the bundle.
* `g1za_isStrongBundleMap`: a base map which is sc-smooth and a family of sc-operators depending
  sc-smoothly on the parameter `a` give a strong bundle map (Definition 2.6.1), for `i = 0` and
  `i = 1`.
* `g1za_RN`, `g1za_RT`: the strong bundle retractions `((a, v), ξ) ↦ ((a, π_a v), Π_a ξ)` of the
  node chart near `a₀` and `((τ, w), ξ) ↦ ((τ, π_c w), Π_c ξ)` of the torus chart.
* `g1za_Phi`, `g1za_Psi`; **`g1za_Phi_isStrongBundleMap`**, **`g1za_Psi_isStrongBundleMap`**: the
  transition `((a, v), ξ) ↦ (T(a, v), ξ̃)` covering `T` of `GWMemoir.G1YA4` and its reverse are
  strong bundle maps.
* **`g1za_Psi_Phi`**, **`g1za_Phi_Psi`**: they are inverse to each other between the local strong
  bundle retracts `K_N` and `K_T`.
* **`g1za_Phi_lift`**: `⊕̂_c f(ξ̃) ∘ π_{τ(a)} = ⊕̂_a f(ξ) ∘ π_a` on `ℂ`: the coefficient of `dζ̄`
  in the flat coordinate `ζ` is carried over as a function; there is no factor, since the
  transition is covered by the identity of `ℂ`.
* **`g1za_bundle_trans_exists`**: the statement at an arbitrary point `(a₀, v₀)`, `a₀ ≠ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT
open BasicConstruction StrongBundle

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The fibres over `a ≠ 0` -/

section Core

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF)
  {c : ℂ} (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "HFD" => gwIsoFD_formsDense J hF hS δ h0 hmono

variable (h0 hmono) in
/-- The projections `Π_a` of the fibre `X` of the forms. -/
abbrev g1za_P (a : ℂ) : ScOperator XX XX := gwIsoFI_proj J S j hβ hF hS (HFD) a

local notation "PP" => g1za_P J S j h0 hmono hS hF hβ

include ha0 ha1 in
/-- **For `0 < |a| < a₁`, `Π_a ξ = ξ` exactly when `⊖̂_a f(ξ) = 0`.** -/
theorem g1za_core_iff (x : (XX) 0) :
    (PP) a 0 x = x ↔ G1zaCore J F hS hF β a x := by
  have hreg := gwIsoCmpA_glue_mem_reg J hS hF F (g1za_mem_space J hS hF x)
  have hr := gwIsoCmpA_isFormRep_glue J (gwIsoKD_charts_of_std hF hS) F hF
    (g1za_mem_space J hS hF x)
  have h1 := gwIsoCmp_proj_iff S j hS hF hβ ha0 ha1 hreg hr
  rw [gwIsoCmp_mem_regA_iff hreg] at h1
  exact Subtype.ext_iff.trans h1

/-- The fibre `X_a = {ξ : Π_a ξ = ξ}`. -/
def g1za_fib (a : ℂ) : Submodule ℝ ((XX) 0) :=
  LinearMap.range ((PP) a 0 : (XX) 0 →ₗ[ℝ] (XX) 0)

include ha1 in
lemma g1za_mem_fib {x : (XX) 0} :
    x ∈ g1za_fib J S j (h0 := h0) (hmono := hmono) hS hF hβ a ↔ (PP) a 0 x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact gwIsoFI_proj_idem J S j hβ hF hS (HFD) ha1 y
  · exact fun h => ⟨x, h⟩

include ha1 in
/-- **`X_a` is an sc-subspace of `X`.** -/
theorem g1za_fib_isScSubspace :
    (XX).IsScSubspace (g1za_fib J S j (h0 := h0) (hmono := hmono) hS hF hβ a) :=
  (ScBanach.isScSplitting_of_idem ((PP) a) fun x =>
    gwIsoFI_proj_idem J S j hβ hF hS (HFD) ha1 x).1

variable (h0 hmono) in
/-- **The sc-Banach space `X_a`**, with the levels `X_a ∩ H^{2+m,δ_m}`. -/
def g1za_XK : ScBanach := (XX).ofSubspace (g1za_fib_isScSubspace J S j hS hF hβ ha1)

/-- **The sc-isomorphism `(⊕̂_c)⁻¹ ∘ ⊕̂_a : X_a → X_c`**, for `0 < |a|, |c| < a₁`. -/
def g1za_iso : ScIso (g1za_XK J S j h0 hmono hS hF hβ ha1) (g1za_XK J S j h0 hmono hS hF hβ hc1) :=
  g1ya_subIso _ _
    (g1za_ch J F hS hF hβ ha0 (gwIsoKP_a1_half hF ha1) hc0 (gwIsoKP_a1_half hF hc1))
    (g1za_ch J F hS hF hβ hc0 (gwIsoKP_a1_half hF hc1) ha0 (gwIsoKP_a1_half hF ha1))
    (fun x _ => (g1za_mem_fib J S j hS hF hβ hc1).2 ((g1za_core_iff J S j F hS hF hβ hc0 hc1 _).2
      (g1za_ch_spec J F hS hF hβ ha0 _ hc0 _ x).1))
    (fun x _ => (g1za_mem_fib J S j hS hF hβ ha1).2 ((g1za_core_iff J S j F hS hF hβ ha0 ha1 _).2
      (g1za_ch_spec J F hS hF hβ hc0 _ ha0 _ x).1))
    (fun _ hx => g1za_ch_ch J F hS hF hβ ha0 _ hc0 _
      ((g1za_core_iff J S j F hS hF hβ ha0 ha1 _).1 ((g1za_mem_fib J S j hS hF hβ ha1).1 hx)))
    (fun _ hx => g1za_ch_ch J F hS hF hβ hc0 _ ha0 _
      ((g1za_core_iff J S j F hS hF hβ hc0 hc1 _).1 ((g1za_mem_fib J S j hS hF hβ hc1).1 hx)))

/-- **The glued coefficient `⊕̂_a f(x)`, read on `S¹ × S¹`.** -/
def g1za_H (β : ℝ → ℝ) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (x : (XX) 0) (t : G1yaT) : E :=
  gwIsoG_u β a (g1za_f J F hS hF x) ((g1ya_e ha0 ha).symm t)

lemma g1za_H_pi {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (x : (XX) 0) (ζ : ℂ) :
    g1za_H J F hS hF β ha0 ha x (g1ya_pi (g1ya_shape a) ζ) = g1za_L J F hS hF β ha0 ha x ζ := rfl

/-- **`⊕̂_c` of the image under `X_a → X_c` is `⊕̂_a`**, on `S¹ × S¹`. -/
theorem g1za_ch_H {a c : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 2)
    (x : (XX) 0) :
    g1za_H J F hS hF β hc0 hc ((g1za_ch J F hS hF hβ ha0 ha hc0 hc : ScOperator XX XX) 0 x) =
      g1za_H J F hS hF β ha0 ha x := by
  funext t
  obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective (gwIsoT_P c) t
  refine (congrFun (g1za_ch_spec J F hS hF hβ ha0 ha hc0 hc x).2 ζ).trans ?_
  exact congrArg (g1za_H J F hS hF β ha0 ha x) (gwIsoO_pi_C (gwIsoT_P c) (gwIsoT_P a) ζ)

/-- **The sc-isomorphism `X_a → X_c` carries `⊕̂_a` to `⊕̂_c`.** -/
theorem g1za_iso_H (x : (g1za_XK J S j h0 hmono hS hF hβ ha1) 0) :
    g1za_H J F hS hF β hc0 (gwIsoKP_a1_half hF hc1)
        (g1za_iso J S j F hS hF hβ ha0 ha1 hc0 hc1 0 x).1 =
      g1za_H J F hS hF β ha0 (gwIsoKP_a1_half hF ha1) x.1 :=
  g1za_ch_H J F hS hF hβ ha0 _ hc0 _ x.1

end Core

/-! ## 2. Strong bundle maps from families of sc-operators -/

section Gen

variable {Z Z' X Y : ScBanach} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- **Strong bundle maps from families of sc-operators**: for an open `B ⊂ W`, a base map
`φ : U → U'` which is sc-smooth, a parameter `q : U → B` which is sc-smooth, and a family
`T_b : X → Y`, `b ∈ B`, of sc-operators with `(b, ξ) ↦ T_b ξ` sc-smooth on `B ⊕ X`, the map
`(u, ξ) ↦ (φ(u), T_{q(u)} ξ)` is a strong bundle map `U ◁ X → U' ◁ Y`. -/
theorem g1za_isStrongBundleMap {B : Set W} (hB : IsOpen B) {U : Set (Z 0)} {U' : Set (Z' 0)}
    (hU : IsOpen U) {φ : Z 0 → Z' 0} (hφ : IsScSmooth (E := Z) (F := Z') U φ) (hm : MapsTo φ U U')
    {q : Z 0 → W} (hq : IsScSmooth (E := Z) (F := ScBanach.const W) U q) (hqB : MapsTo q U B)
    {T : W → ScOperator X Y}
    (hT : IsScSmooth (E := (ScBanach.const W).prod X) (F := Y) (famDom X B)
      fun p => T p.1 0 p.2) :
    IsStrongBundleMap (E := Z) (F := X) (E' := Z') (F' := Y) U U'
      fun p => (φ p.1, T (q p.1) 0 p.2) := by
  have hUd : IsScDomain Z U := by
    have := (isScDomain_univ Z).inter_isOpen hU
    rwa [univ_inter] at this
  have hT1 : IsScSmooth (E := (ScBanach.const W).prod X.shift) (F := Y.shift)
      (famDom X.shift B) fun p => T p.1 1 p.2 := by
    have h := hT.shift (isScDomain_famDom hB)
    have hdom : IsScDomain ((ScBanach.const W).prod X.shift) (famDom X.shift B) :=
      isScDomain_famDom hB
    refine h.congr hdom fun p _ => ?_
    apply levelMap_eq_of_toBase_eq
    exact (T p.1).toBase_comm 1 p.2
  have key : ∀ {X' Y' : ScBanach} {S : W × X' 0 → Y' 0},
      IsScSmooth (E := (ScBanach.const W).prod X') (F := Y') (famDom X' B) S →
      IsScSmooth (E := Z.prod X') (F := Z'.prod Y') (U ×ˢ univ)
        fun p => (φ p.1, S (q p.1, p.2)) := by
    intro X' Y' S hS
    have hUX : IsScDomain (Z.prod X') (U ×ˢ univ) := by
      have := (isScDomain_univ (Z.prod X')).inter_isOpen
        (hU.preimage continuous_fst : IsOpen (Prod.fst ⁻¹' U : Set ((Z.prod X') 0)))
      rw [univ_inter] at this
      convert this using 1
      ext p; simp
    have h1 := IsScSmooth.comp hUX hUd hφ ((Z.prodFstOp X').isScSmooth hUX) fun p hp => hp.1
    have h2 := IsScSmooth.comp hUX hUd hq ((Z.prodFstOp X').isScSmooth hUX) fun p hp => hp.1
    have h3 := h2.scPair hUX ((Z.prodSndOp X').isScSmooth hUX)
    exact h1.scPair hUX (IsScSmooth.comp hUX (isScDomain_famDom hB) hS h3 fun p hp => hqB hp.1)
  refine ⟨fun p hp => ⟨hm hp.1, mem_univ _⟩, fun _ _ _ _ => rfl,
    fun u _ => ⟨fun h h' => map_add (T (q u) 0) h h', fun r h => map_smul (T (q u) 0) r h⟩,
    fun m k _ u hu hum h hh => ⟨?_, ?_⟩, key hT, ?_⟩
  · obtain ⟨u', rfl⟩ := hum
    obtain ⟨y, hy⟩ := (hφ 0).mem_range m u' hu
    exact ⟨y, hy⟩
  · obtain ⟨h', rfl⟩ := hh
    exact ⟨T (q u) k h', (T (q u)).toBase_comm k h'⟩
  · have hUX : IsScDomain (Z.prod X.shift) (U ×ˢ univ) := by
      have := (isScDomain_univ (Z.prod X.shift)).inter_isOpen
        (hU.preimage continuous_fst : IsOpen (Prod.fst ⁻¹' U : Set ((Z.prod X.shift) 0)))
      rw [univ_inter] at this
      convert this using 1
      ext p; simp
    refine IsScSmooth.congr hUX ?_ (key hT1)
    intro p _
    refine Prod.ext rfl ?_
    change T (q p.1) 1 p.2 = Function.invFun (Y.toBase 1) (T (q p.1) 0 (X.toBase 1 p.2))
    rw [← (T (q p.1)).toBase_comm 1, Function.leftInverse_invFun (Y.toBase_injective 1)]

/-- A family in the class `IsScFam n` for every `n` is sc-smooth. -/
lemma g1za_smooth_of_fam {B : Set W} (hB : IsOpen B) {T : W → ScOperator X Y}
    (h : ∀ n, IsScFam n W X Y B T) :
    IsScSmooth (E := (ScBanach.const W).prod X) (F := Y) (famDom X B) fun p => T p.1 0 p.2 :=
  fun n => (h n).isSck hB

end Gen

/-! ## 3. The transition of the bundle -/

section Trans

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "HFD" => gwIsoFD_formsDense J hF hS δ h0 hmono
local notation "PP" => g1za_P J S j h0 hmono hS hF hβ
local notation "ZB" => ScBanach.prod (ScBanach.const ℂ) (sectionSc A δ h0 hmono hD)
local notation "FA" => g1ya_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1
local notation "BA" => g1ya_bwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1
local notation "KN" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)
local notation "KT" => ScSplicing.core (g1ya_torSplicing S j hD hF hδ0 hβ hc1)
local notation "HA" => gwIsoKP_a1_half hF ha1
local notation "HC" => gwIsoKP_a1_half hF hc1
local notation "UPF" => g1za_ch J F hS hF hβ ha0 (HA) hc0 (HC)
local notation "DNF" => g1za_ch J F hS hF hβ hc0 (HC) ha0 (HA)
local notation "FW" => g1za_Fw J F hS hF hβ ha0 (HA)
local notation "RV" => g1za_Rv J F hS hF hβ ha0 (HA)

/-- The parameters `W_{a₀} ∩ {|a| < a₁}` of the node chart near `a₀`. -/
def g1za_BN (hF : gwIsoKI_Far A) (a₀ : ℂ) : Set ℂ := gwIsoPa_W a₀ ∩ {a | ‖a‖ < gwIsoKP_a1 A hF}

lemma g1za_isOpen_BN : IsOpen (g1za_BN hF a₀) :=
  (gwIsoPa_isOpen_W a₀).inter (isOpen_lt continuous_norm continuous_const)

/-- The parameters `{τ : τ - τ(a₀) ∈ Σ_{a₀}}` of the torus chart near `τ(a₀)`. -/
abbrev g1za_BT (hF : gwIsoKI_Far A) (a₀ : ℂ) : Set ℂ := g1ya_imT a₀ (gwIsoKP_a1 A hF)

/-- **The strong bundle retraction of the node chart**, `((a, v), ξ) ↦ ((a, π_a v), Π_a ξ)`. -/
def g1za_RN (p : (ZB) 0 × (XX) 0) : (ZB) 0 × (XX) 0 :=
  ((p.1.1, gwIsoLS_proj S j hβ hF hD p.1.1 p.1.2), (PP) p.1.1 0 p.2)

/-- **The strong bundle retraction of the torus chart**, `((τ, w), ξ) ↦ ((τ, π_c w), Π_c ξ)`:
the fibre is the fixed space `X_c`. -/
def g1za_RT (c : ℂ) (p : (ZB) 0 × (XX) 0) : (ZB) 0 × (XX) 0 :=
  ((p.1.1, gwIsoLS_proj S j hβ hF hD c p.1.2), (PP) c 0 p.2)

/-- **The transition of the bundle**: `((a, v), ξ) ↦ (T(a, v), (⊕̂_c)⁻¹ ⊕̂_{a₀} (Fw_a ξ))`. -/
def g1za_Phi (p : (ZB) 0 × (XX) 0) : (ZB) 0 × (XX) 0 := (FA p.1, (UPF) 0 ((FW) p.1.1 0 p.2))

/-- **The reverse transition**: `((τ, w), ξ) ↦ (B(τ, w), Rv_b ((⊕̂_{a₀})⁻¹ ⊕̂_c ξ))`,
`b = b(τ - τ(a₀))`. -/
def g1za_Psi (p : (ZB) 0 × (XX) 0) : (ZB) 0 × (XX) 0 := (BA p.1, (RV) (BA p.1).1 0 ((DNF) 0 p.2))

lemma g1za_prod_fst_smooth {U : Set ((ZB) 0)} (hU : IsOpen U) :
    IsScSmooth (E := ZB) (F := ScBanach.const ℂ) U fun p => p.1 := by
  have hUd : IsScDomain (ZB) U := by
    have := (isScDomain_univ (ZB)).inter_isOpen hU
    rwa [univ_inter] at this
  exact ((ScBanach.const ℂ).prodFstOp SE).isScSmooth hUd

lemma g1za_isOpen_fam {B : Set ℂ} (hB : IsOpen B) : IsOpen (famDom SE B) :=
  hB.preimage continuous_fst

include hδ0 in
/-- `((a, v), ξ) ↦ ((a, π_a v), Π_a ξ)` is a strong bundle retraction near `a₀`. -/
theorem g1za_RN_isStrongBundleRetraction :
    IsStrongBundleRetraction (E := ZB) (F := XX) (famDom SE (g1za_BN hF a₀))
      (g1za_RN J S j hD hS hF hβ) where
  toIsStrongBundleMap := by
    have hB := g1za_isOpen_BN hF (a₀ := a₀)
    have hU := isScDomain_famDom (X := SE) hB
    have h1 := g1za_prod_fst_smooth hD (g1za_isOpen_fam hD hB)
    have h2 : IsScSmooth (E := ZB) (F := SE) (famDom SE (g1za_BN hF a₀))
        fun p => gwIsoLS_proj S j hβ hF hD p.1 p.2 :=
      (gwIsoLS_splicing S j hβ hF hD hδ0).isScSmooth.of_subset hU
        fun p hp => And.intro hp.2 (mem_univ p.2)
    exact g1za_isStrongBundleMap hB (g1za_isOpen_fam hD hB) (h1.scPair hU h2) (fun p hp => hp) h1
      (fun p hp => hp) (T := PP)
      ((gwIsoFI_proj_isScSmooth J S j hβ hF hS (HFD)).of_subset
        (isScDomain_famDom (X := XX) hB) fun p hp => hp.2)
  idem p hp := Prod.ext (Prod.ext rfl
    (DFunLike.congr_fun (gwIsoLS_proj_idem S j hβ hF hD hp.1.2) p.1.2))
    (gwIsoFI_proj_idem J S j hβ hF hS (HFD) hp.1.2 p.2)

include hδ0 hc1 in
/-- `((τ, w), ξ) ↦ ((τ, π_c w), Π_c ξ)` is a strong bundle retraction over `{Re τ > 0}`. -/
theorem g1za_RT_isStrongBundleRetraction :
    IsStrongBundleRetraction (E := ZB) (F := XX) (famDom SE g1ya_half)
      (g1za_RT J S j hD hS hF hβ c) where
  toIsStrongBundleMap := by
    have hB : IsOpen (g1ya_half : Set ℂ) := g1ya_isOpen_half
    have hU := isScDomain_famDom (X := SE) hB
    have h1 := g1za_prod_fst_smooth hD (g1za_isOpen_fam hD hB)
    exact g1za_isStrongBundleMap hB (g1za_isOpen_fam hD hB)
      (h1.scPair hU (g1ya_tor_proj_isScSmooth S j hD hF hδ0 hβ hc1)) (fun p hp => hp) h1
      (fun p hp => hp) (T := fun _ => (PP) c)
      (g1za_smooth_of_fam hB fun n => isScFam_const n _ _)
  idem p hp := Prod.ext (Prod.ext rfl
    (DFunLike.congr_fun (gwIsoLS_proj_idem S j hβ hF hD hc1) p.1.2))
    (gwIsoFI_proj_idem J S j hβ hF hS (HFD) hc1 p.2)

/-- **The transition is a strong bundle map** (Definition 2.6.1 of the book; sc-smooth for `i = 0`
and `i = 1`). -/
theorem g1za_Phi_isStrongBundleMap :
    IsStrongBundleMap (E := ZB) (F := XX) (E' := ZB) (F' := XX) (famDom SE (g1za_BN hF a₀))
      (famDom SE (g1za_BT hF a₀)) (g1za_Phi J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1) := by
  have hB := g1za_isOpen_BN hF (a₀ := a₀)
  have hU := isScDomain_famDom (X := SE) hB
  refine g1za_isStrongBundleMap hB (g1za_isOpen_fam hD hB)
    ((g1ya_fwA_scSmooth S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1).of_subset hU fun p hp => hp.1)
    (fun p hp => ?_) (g1za_prod_fst_smooth hD (g1za_isOpen_fam hD hB)) (fun p hp => hp)
    (T := fun a => (UPF).comp ((FW) a))
    ((g1za_smooth_of_fam (T := fun a => (UPF).comp ((FW) a)) (gwIsoPa_isOpen_W a₀)
      fun n => ?_).of_subset (isScDomain_famDom (X := XX) hB) fun p hp => hp.1)
  · change g1ya_tau a₀ p.1 - g1ya_shape a₀ ∈ gwIsoQG_Sig a₀ (gwIsoKP_a1 A hF)
    have h1 : g1ya_tau a₀ p.1 - g1ya_shape a₀ = gwIsoPa_shape a₀ p.1 := add_sub_cancel_left _ _
    have e := gwIsoQG_b_shape ha0 p.1
    rw [h1]
    refine ⟨hp.1.2.2, ?_, ?_⟩
    · rw [e]; exact hp.1
    · rw [e]; exact hp.2
  · exact (g1za_Fw_isScFam J F hS hF hβ ha0 (HA) n).sandwich (UPF) (ScOperator.id (XX))

/-- **The reverse transition is a strong bundle map.** -/
theorem g1za_Psi_isStrongBundleMap :
    IsStrongBundleMap (E := ZB) (F := XX) (E' := ZB) (F' := XX) (famDom SE (g1za_BT hF a₀))
      (famDom SE (g1za_BN hF a₀)) (g1za_Psi J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1) := by
  have hB : IsOpen (g1za_BT hF a₀) := g1ya_isOpen_imT (hF := hF) ha0 ha1
  refine g1za_isStrongBundleMap hB (g1za_isOpen_fam hD hB)
    (g1ya_bwA_scSmooth S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1) (fun p hp => And.intro hp.2.1 hp.2.2)
    (g1za_prod_fst_smooth hD (g1za_isOpen_fam hD hB)) (fun p hp => hp)
    (T := fun τ => ((RV) (gwIsoQG_b a₀ (τ - g1ya_shape a₀))).comp (DNF))
    (g1za_smooth_of_fam (T := fun τ => ((RV) (gwIsoQG_b a₀ (τ - g1ya_shape a₀))).comp (DNF)) hB
      fun n => ?_)
  have h1 : IsScFam n ℂ (XX) (XX) (g1za_BT hF a₀)
      fun τ => (RV) (gwIsoQG_b a₀ (τ - g1ya_shape a₀)) :=
    gwIsoQ_isScFam_comp_contDiffOn (g1za_Rv_isScFam J F hS hF hβ ha0 (HA) n) hB
      ((gwIsoQG_b_contDiffOn ha0 (HA)).comp (contDiff_id.sub contDiff_const).contDiffOn
        fun τ hτ => mem_ball_zero_iff.2 hτ.1) fun τ hτ => hτ.2.1
  exact h1.sandwich (ScOperator.id (XX)) (DNF)

/-! ## 4. The two transitions are inverse to each other -/

/-- The local strong bundle retract of the node chart near `a₀`: `(a, v)` in the core over
`a ∈ W_{a₀}`, and `ξ ∈ X_a`. -/
def g1za_KN (a₀ : ℂ) : Set ((ZB) 0 × (XX) 0) :=
  {p | p.1.1 ∈ gwIsoPa_W a₀ ∧ p.1 ∈ KN ∧ (PP) p.1.1 0 p.2 = p.2}

/-- The local strong bundle retract of the torus chart near `τ(a₀)`: `(τ, w)` with
`τ - τ(a₀) ∈ Σ_{a₀}`, `w ∈ K_c`, and `ξ ∈ X_c`. -/
def g1za_KT (a₀ : ℂ) : Set ((ZB) 0 × (XX) 0) :=
  {p | p.1.1 ∈ g1za_BT hF a₀ ∧ p.1 ∈ KT ∧ (PP) c 0 p.2 = p.2}

/-- **`K_N` is the image of the strong bundle retraction `g1za_RN`.** -/
theorem g1za_KN_eq : g1za_KN J S j hD hS hF hδ0 hβ a₀ =
    g1za_RN J S j hD hS hF hβ '' (famDom SE (g1za_BN hF a₀) ×ˢ univ) := by
  ext p
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨p, ⟨⟨h1, h2.1⟩, mem_univ _⟩, Prod.ext (Prod.ext rfl h2.2) h3⟩
  · rintro ⟨q, ⟨hq, -⟩, rfl⟩
    exact ⟨hq.1, ⟨hq.2, DFunLike.congr_fun (gwIsoLS_proj_idem S j hβ hF hD hq.2) q.1.2⟩,
      gwIsoFI_proj_idem J S j hβ hF hS (HFD) hq.2 _⟩

include ha0 ha1 in
/-- On `Σ_{a₀}` the real part of `τ` is positive. -/
lemma g1za_BT_pos {τ : ℂ} (hτ : τ ∈ g1za_BT hF a₀) : 0 < τ.re := by
  have h := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hτ.1)).1
  have h2 : (τ - g1ya_shape a₀).re = τ.re - (gwIsoT_P a₀).L := rfl
  rw [h2, gwIsoT_P_L ha0 (HA)] at h
  linarith [four_lt_glLength ha0 (HA)]

include ha0 ha1 in
/-- **`K_T` is the image of the strong bundle retraction `g1za_RT`** over `Σ_{a₀}`. -/
theorem g1za_KT_eq : g1za_KT J S j hD hS hF hδ0 hβ hc1 a₀ =
    g1za_RT J S j hD hS hF hβ c '' (famDom SE (g1za_BT hF a₀) ×ˢ univ) := by
  ext p
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨p, ⟨h1, mem_univ _⟩, Prod.ext (Prod.ext rfl h2.2) h3⟩
  · rintro ⟨q, ⟨hq, -⟩, rfl⟩
    exact ⟨hq, (g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).2
      ⟨g1za_BT_pos hF ha0 ha1 hq, DFunLike.congr_fun (gwIsoLS_proj_idem S j hβ hF hD hc1) q.1.2⟩,
      gwIsoFI_proj_idem J S j hβ hF hS (HFD) hc1 _⟩

/-- **The transition maps `K_N` into `K_T`, and the reverse transition inverts it.** -/
theorem g1za_Psi_Phi {p : (ZB) 0 × (XX) 0} (hp : p ∈ g1za_KN J S j hD hS hF hδ0 hβ a₀) :
    g1za_Phi J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 p ∈ g1za_KT J S j hD hS hF hδ0 hβ hc1 a₀ ∧
      g1za_Psi J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1
        (g1za_Phi J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 p) = p := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hlt := ((gwIsoLS_core_iff S j hβ hF hD hδ0 _ _).1 h2).1
  have hcore := (g1za_core_iff J S j F hS hF hβ (gwIsoPa_W_ne h1) hlt p.2).1 h3
  have hb : BA (FA p.1) = p.1 := g1ya_bwA_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 h1 h2
  refine ⟨⟨((g1za_Phi_isStrongBundleMap J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1).mapsTo
      ⟨⟨h1, hlt⟩, mem_univ p.2⟩).1, g1ya_fwA_mem S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 h1,
    (g1za_core_iff J S j F hS hF hβ hc0 hc1 _).2 (g1za_ch_spec J F hS hF hβ ha0 _ hc0 _ _).1⟩,
    Prod.ext hb ?_⟩
  change (RV) (BA (FA p.1)).1 0 ((DNF) 0 ((UPF) 0 ((FW) p.1.1 0 p.2))) = p.2
  rw [hb, g1za_ch_ch J F hS hF hβ ha0 _ hc0 _ (g1za_Fw_spec J F hS hF hβ ha0 (HA) h1 p.2).1]
  exact g1za_Rv_Fw J F hS hF hβ ha0 (HA) h1 hcore

/-- **The reverse transition maps `K_T` into `K_N`, and the transition inverts it.** -/
theorem g1za_Phi_Psi {p : (ZB) 0 × (XX) 0} (hp : p ∈ g1za_KT J S j hD hS hF hδ0 hβ hc1 a₀) :
    g1za_Psi J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 p ∈ g1za_KN J S j hD hS hF hδ0 hβ a₀ ∧
      g1za_Phi J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1
        (g1za_Psi J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 p) = p := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨k1, k2, k3⟩ := g1ya_bwA_spec S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 h1 h2
  have hlt := ((gwIsoLS_core_iff S j hβ hF hD hδ0 _ _).1 k1).1
  have hcore := (g1za_core_iff J S j F hS hF hβ hc0 hc1 p.2).1 h3
  refine ⟨⟨k2, k1, (g1za_core_iff J S j F hS hF hβ (gwIsoPa_W_ne k2) hlt _).2
    (g1za_Rv_spec J F hS hF hβ ha0 (HA) k2 _).1⟩, Prod.ext k3 ?_⟩
  change (UPF) 0 ((FW) (BA p.1).1 0 ((RV) (BA p.1).1 0 ((DNF) 0 p.2))) = p.2
  rw [g1za_Fw_Rv J F hS hF hβ ha0 (HA) k2 (g1za_ch_spec J F hS hF hβ hc0 _ ha0 _ p.2).1]
  exact g1za_ch_ch J F hS hF hβ hc0 _ ha0 _ hcore

/-! ## 5. The coefficient -/

/-- **The transition of the coefficient is covered by the identity of `ℂ`**: for `a ∈ W_{a₀}` and
every `ξ`, `⊕̂_c f(ξ̃)(π_{τ(a)} ζ) = ⊕̂_a f(ξ)(π_a ζ)`. -/
theorem g1za_Phi_lift (p : (ZB) 0 × (XX) 0) (hW : p.1.1 ∈ gwIsoPa_W a₀) (ζ : ℂ) :
    g1za_H J F hS hF β hc0 (HC) (g1za_Phi J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 p).2
        (g1ya_pi (g1ya_tau a₀ p.1.1) ζ) =
      g1za_H J F hS hF β (gwIsoPa_W_ne hW) hW.2.1 p.2 (g1ya_pi (g1ya_shape p.1.1) ζ) := by
  have hL : (gwIsoO_P a₀ (gwIsoPa_shape a₀ p.1.1)).L = (g1ya_tau a₀ p.1.1).re := by
    rw [gwIsoO_P_L ha0 (HA) hW.2.2, g1ya_tau, Complex.add_re]
    change _ = (gwIsoT_P a₀).L + _
    rw [gwIsoT_P_L ha0 (HA)]
  have hθ : (gwIsoO_P a₀ (gwIsoPa_shape a₀ p.1.1)).ϑ = (g1ya_tau a₀ p.1.1).im := rfl
  have h3 : g1ya_pi (g1ya_tau a₀ p.1.1) ζ =
      (gwIsoT_pi (gwIsoO_P a₀ (gwIsoPa_shape a₀ p.1.1)) ζ : G1yaT) := by
    rw [g1ya_pi, ← hL, ← hθ]
    rfl
  have h4 : (gwIsoT_pi (gwIsoO_P a₀ (gwIsoPa_shape a₀ p.1.1)) ζ : G1yaT) =
      g1ya_pi (g1ya_shape a₀) (g1za_xiR a₀ p.1.1 ζ) :=
    (gwIsoO_pi_C (gwIsoO_P a₀ (gwIsoPa_shape a₀ p.1.1)) (gwIsoT_P a₀) ζ).symm
  refine (congrFun (g1za_ch_H J F hS hF hβ ha0 (HA) hc0 (HC) ((FW) p.1.1 0 p.2)) _).trans ?_
  rw [h3, h4, g1za_H_pi, (g1za_Fw_spec J F hS hF hβ ha0 (HA) hW p.2).2, g1za_H_pi]
  exact congrArg _ (gwIsoO_C_C (gwIsoO_P a₀ (gwIsoPa_shape a₀ p.1.1)) (gwIsoT_P a₀) ζ)

include hδ0 ha0 ha1 in
/-- **The transition of the bundle at an arbitrary point with `a₀ ≠ 0`.**  There are open sets
`B ∋ a₀` of gluing parameters, `B ⊂ {0 < |a| < a₁}`, and `B' ∋ τ(a₀)` of shapes,
`B' ⊂ {Re τ > 0}`, and strong bundle maps `Φ` over `B`, `Ψ` over `B'`, which restrict to mutually
inverse bijections between the local strong bundle retracts `{R_N p = p}` of the node chart and
`{R_T p = p}` of the torus chart.  For `Φ((a, v), ξ) = ((τ, w), ξ̃)` one has `τ = τ(a) + m i` with
an integer `m`, and on `ℂ` both `⊕_c η_w ∘ π_τ = ⊕_a η_v ∘ π_a` and
`⊕̂_c f(ξ̃) ∘ π_τ = ⊕̂_a f(ξ) ∘ π_a`. -/
theorem g1za_bundle_trans_exists :
    ∃ (B B' : Set ℂ) (Φ Ψ : (ZB) 0 × (XX) 0 → (ZB) 0 × (XX) 0),
      IsOpen B ∧ IsOpen B' ∧ a₀ ∈ B ∧ g1ya_shape a₀ ∈ B' ∧
      (∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < gwIsoKP_a1 A hF) ∧ (∀ τ ∈ B', 0 < τ.re) ∧
      IsStrongBundleRetraction (E := ZB) (F := XX) (famDom SE B) (g1za_RN J S j hD hS hF hβ) ∧
      IsStrongBundleRetraction (E := ZB) (F := XX) (famDom SE B') (g1za_RT J S j hD hS hF hβ c) ∧
      IsStrongBundleMap (E := ZB) (F := XX) (E' := ZB) (F' := XX) (famDom SE B) (famDom SE B') Φ ∧
      IsStrongBundleMap (E := ZB) (F := XX) (E' := ZB) (F' := XX) (famDom SE B') (famDom SE B) Ψ ∧
      (∀ p, p.1.1 ∈ B → g1za_RN J S j hD hS hF hβ p = p →
        g1za_RT J S j hD hS hF hβ c (Φ p) = Φ p ∧ Ψ (Φ p) = p) ∧
      (∀ p, p.1.1 ∈ B' → g1za_RT J S j hD hS hF hβ c p = p →
        g1za_RN J S j hD hS hF hβ (Ψ p) = Ψ p ∧ Φ (Ψ p) = p) ∧
      ∀ p, p.1.1 ∈ B → ∃ (h0' : p.1.1 ≠ 0) (h1' : ‖p.1.1‖ < 1 / 2),
        (∃ m : ℤ, (Φ p).1.1 = g1ya_shape p.1.1 + (m : ℂ) * Complex.I) ∧
        (∀ ζ : ℂ, g1ya_G hD β hc0 (HC) (Φ p).1.2 (g1ya_pi (Φ p).1.1 ζ) =
          g1ya_G hD β h0' h1' p.1.2 (g1ya_pi (g1ya_shape p.1.1) ζ)) ∧
        ∀ ζ : ℂ, g1za_H J F hS hF β hc0 (HC) (Φ p).2 (g1ya_pi (Φ p).1.1 ζ) =
          g1za_H J F hS hF β h0' h1' p.2 (g1ya_pi (g1ya_shape p.1.1) ζ) := by
  have hmem : a₀ ∈ g1za_BN hF a₀ := ⟨gwIsoPa_mem_W ha0 (HA), ha1⟩
  have hΦ := g1za_Phi_isStrongBundleMap J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1
  refine ⟨g1za_BN hF a₀, g1za_BT hF a₀, g1za_Phi J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1,
    g1za_Psi J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1, g1za_isOpen_BN hF,
    g1ya_isOpen_imT (hF := hF) ha0 ha1, hmem, ?_, fun a ha => ⟨gwIsoPa_W_ne ha.1, ha.2⟩,
    fun τ hτ => g1za_BT_pos hF ha0 ha1 hτ,
    g1za_RN_isStrongBundleRetraction J S j hD hS hF hδ0 hβ, ?_, hΦ,
    g1za_Psi_isStrongBundleMap J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1, fun p hp hR => ?_,
    fun p hp hR => ?_, fun p hp => ⟨gwIsoPa_W_ne hp.1, hp.1.2.1, ?_, fun ζ => ?_, fun ζ => ?_⟩⟩
  · have h : (a₀, (0 : SE 0)) ∈ famDom SE (g1za_BN hF a₀) := hmem
    have h2 := (hΦ.mapsTo (⟨h, mem_univ (0 : (XX) 0)⟩ :
      ((a₀, (0 : SE 0)), (0 : (XX) 0)) ∈ famDom SE (g1za_BN hF a₀) ×ˢ univ)).1
    have h3 : g1ya_tau a₀ a₀ ∈ g1za_BT hF a₀ := h2
    rwa [g1ya_tau_self] at h3
  · have hB : IsOpen (g1za_BT hF a₀) := g1ya_isOpen_imT (hF := hF) ha0 ha1
    have h1 := g1za_prod_fst_smooth hD (g1za_isOpen_fam hD hB)
    refine ⟨g1za_isStrongBundleMap hB (g1za_isOpen_fam hD hB)
      (h1.scPair (isScDomain_famDom (X := SE) hB)
        ((g1ya_tor_proj_isScSmooth S j hD hF hδ0 hβ hc1).of_subset
          (isScDomain_famDom (X := SE) hB) fun p hp => g1za_BT_pos hF ha0 ha1 hp))
      (fun p hp => hp) h1 (fun p hp => hp) (T := fun _ => (PP) c)
      (g1za_smooth_of_fam hB fun n => isScFam_const n _ _), fun p hp => ?_⟩
    exact (g1za_RT_isStrongBundleRetraction J S j hD hS hF hδ0 hβ hc1).idem p
      ⟨g1za_BT_pos hF ha0 ha1 hp.1, mem_univ _⟩
  · have hK : p ∈ g1za_KN J S j hD hS hF hδ0 hβ a₀ :=
      ⟨hp.1, ⟨hp.2, congrArg (fun q => q.1.2) hR⟩, congrArg Prod.snd hR⟩
    obtain ⟨⟨k1, k2, k3⟩, k4⟩ := g1za_Psi_Phi J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hK
    exact ⟨Prod.ext (Prod.ext rfl k2.2) k3, k4⟩
  · have hK : p ∈ g1za_KT J S j hD hS hF hδ0 hβ hc1 a₀ :=
      ⟨hp, ⟨g1za_BT_pos hF ha0 ha1 hp, congrArg (fun q => q.1.2) hR⟩, congrArg Prod.snd hR⟩
    obtain ⟨⟨k1, k2, k3⟩, k4⟩ := g1za_Phi_Psi J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hK
    exact ⟨Prod.ext (Prod.ext rfl k2.2) k3, k4⟩
  · exact g1ya_tau_eq ha0 (HA) (gwIsoPa_W_ne hp.1) hp.1.2.1
  · exact g1ya_fwA_lift S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hp.1 p.1.2 ζ
  · exact g1za_Phi_lift J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 p hp.1 ζ

end Trans

/-! ## 6. A witness -/

/-- **A witness for the hypotheses**: on `ℝ⁴` there are an almost complex structure and
data with all the hypotheses of this file, among them the gluing data `F` of the forms. -/
theorem g1za_witness :
    ∃ (_ : AlmostComplexStructure Euc4 Euc4)
      (A : SectionAtlas (E := Euc4) sphereNode (fun _ => (0 : Euc4))) (_ : gwIso_Sym A)
      (_ : Fin A.nn) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (_ : FormGlueN A)
      (_ : SectionsDense A δ h0 hmono) (_ : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (β : ℝ → ℝ)
      (c a₀ : ℂ), 0 < δ 0 ∧ IsCutoff β ∧ c ≠ 0 ∧ ‖c‖ < gwIsoKP_a1 A hF ∧
        a₀ ≠ 0 ∧ ‖a₀‖ < gwIsoKP_a1 A hF := by
  obtain ⟨A, S, j, δ, h0, hmono, hD, hS, hF, β, c, hδ, hβ, hc0, hc1⟩ := g1ya_witness Euc4
  obtain ⟨F⟩ := gwIsoKD_nonempty_glue (gwIsoKD_charts_of_std hF hS) S2_target
  exact ⟨jR4, A, S, j, δ, h0, hmono, F, hD, hS, hF, β, c, c, hδ, hβ, hc0, hc1, hc0, hc1⟩

end GWMemoir
