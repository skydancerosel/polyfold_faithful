import GWMemoir.G2D5
import GWMemoir.G1YE5
import GWMemoir.GwIsoFormThm

/-!
# The bundle over the torus charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 and §3.6 (pp. 91–98), for
tori `T_τ = ℂ/(iℤ + τℤ)` and maps into `E/Λ`, read through the 2021 book, Definition 17.7.1.

`X` is the space of forms of `GWMemoir.G1ZA2`, `X_c = P_c(X)` the fibre at a fixed parameter
`c ≠ 0`, and `H = H_c : X_c → H²(S¹ × S¹, E)` the reading.

* `g2d_lin P Q b = Re b · P + Im b · Q`: an sc-operator, sc-smooth in `(b, x)`; `g2d_lin_fam`.
* **`g2d_sop M b`**: the operator `X → X_c` with `H(S x) = b · H(x) ∘ M⁻¹`, `M ∈ SL₂(ℤ)`,
  `b ∈ ℂ` acting on `(E, J₀)`.
* `g2dTs τ v h`: the `(0,1)`-form on `T_τ` with value `v⁻¹ h` on `∂_s`; **`g2dTs_rel`**: over the
  isomorphism `M : Ψ(z) → Ψ(M z)` the forms `(v, h)` and `(v', h')` correspond when
  `h' ∘ M = v' c̄⁻¹ v⁻¹ h`, `c = c(M, τ)`.
* **`g2dTor`**: the bundle data over the torus chart with `τ` in a slice `D` at `τ₀`: total space
  `{(z, ξ) : ξ ∈ X_c}`; `ξ` over `z`, `τ = τ(z)`, is the form with value
  `(\bar ν)⁻¹ H(ξ)` on `∂_s`, `ν = τ + \bar τ₀`; `A ∈ Stab(τ₀)` acts by the push-forward of forms,
  which in this trivialization is **`H(A ∗ ξ) = c(A, τ₀) H(ξ) ∘ A⁻¹`** (`g2dTor_act_H`), independent
  of `z`; for `A = -1` the factor is `-1`.
* **`g2dTor_loc`**: the local condition between two torus charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. Combinations of two operators -/

section Lin

variable {X Y Z : ScBanach} (P Q : ScOperator X Y)

/-- **`Re b · P + Im b · Q`.** -/
def g2d_lin (b : ℂ) : ScOperator X Y where
  lvl m := b.re • P m + b.im • Q m
  incl_comm m x := by
    simp only [add_apply, smul_apply, map_add, map_smul, P.incl_comm, Q.incl_comm]

lemma g2d_lin_apply (b : ℂ) (m : ℕ) (x : X m) :
    g2d_lin P Q b m x = b.re • P m x + b.im • Q m x := rfl

/-- `(b, x) ↦ (Re b · P + Im b · Q) x` is sc-smooth. -/
theorem g2d_lin_smooth : IsScSmooth (E := (ScBanach.const ℂ).prod X) (F := Y) univ
    fun p => g2d_lin P Q p.1 0 p.2 := by
  have e : ∀ m (x : ((ScBanach.const ℂ).prod X) m), Y.toBase m (g2d_lin P Q x.1 m x.2) =
      g2d_lin P Q (((ScBanach.const ℂ).prod X).toBase m x).1 0
        (((ScBanach.const ℂ).prod X).toBase m x).2 := by
    intro m x
    rw [ScBanach.prod_toBase, ScBanach.const_toBase, ScOperator.toBase_comm]
  refine IsScSmooth.of_contDiffOn_levels (isScDomain_univ _) (fun m x _ => ⟨_, e m x⟩) fun m => ?_
  have e2 : levelMap (E := (ScBanach.const ℂ).prod X) (F := Y)
      (fun p => g2d_lin P Q p.1 0 p.2) m =
      fun x : ((ScBanach.const ℂ).prod X) m => g2d_lin P Q x.1 m x.2 :=
    funext fun x => levelMap_eq_of_toBase_eq (e m x)
  rw [e2]
  have h1 : ContDiff ℝ ∞ fun x : ℂ × X m => x.1.re • P m x.2 + x.1.im • Q m x.2 :=
    ((Complex.reCLM.contDiff.comp contDiff_fst).smul ((P m).contDiff.comp contDiff_snd)).add
      ((Complex.imCLM.contDiff.comp contDiff_fst).smul ((Q m).contDiff.comp contDiff_snd))
  exact h1.contDiffOn

/-- **Smooth coefficients**: `(b, x) ↦ (Re z(b) · P + Im z(b) · Q) (T_b x)` is sc-smooth. -/
theorem g2d_lin_fam {B : Set ℂ} (hB : IsOpen B) {z : ℂ → ℂ} (hz : ContDiffOn ℝ ∞ z B)
    {T : ℂ → ScOperator Z X} (hT : IsScSmooth (E := (ScBanach.const ℂ).prod Z) (F := X)
      (famDom Z B) fun p => T p.1 0 p.2) :
    IsScSmooth (E := (ScBanach.const ℂ).prod Z) (F := Y) (famDom Z B)
      fun p => (g2d_lin P Q (z p.1)).comp (T p.1) 0 p.2 := by
  have h1 : IsScSmooth (E := (ScBanach.const ℂ).prod Z) (F := ScBanach.const ℂ) (famDom Z B)
      fun p => z p.1 := by
    refine IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_famDom hB) ?_
    exact hz.comp contDiff_fst.contDiffOn fun p hp => hp
  exact IsScSmooth.comp (F := (ScBanach.const ℂ).prod X) (isScDomain_famDom hB)
    (isScDomain_univ _) (g2d_lin_smooth P Q) (h1.scPair (isScDomain_famDom hB) hT)
    (mapsTo_univ _ _)

end Lin

/-! ## 2. The operators `H(S x) = b · H(x) ∘ M⁻¹` -/

section Sop

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) (J₀ : E →L[ℝ] E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 2)

local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "HH" => g1za_H J F hS hF β hc0 hc

/-- The operator with `H(x') = z · H(x) ∘ M⁻¹`, `z ∈ ℂ` fixed. -/
def g2d_sop1 (M : SL2) (z : ℂ) : ScOperator XX XX :=
  g2d_op J F hS hF hβ hc0 hc hc0 hc (g1ya_sl_loc M⁻¹) (g2d_mul J₀ z)

/-- **The operator `S` with `H(S x) = b · H(x) ∘ M⁻¹`.** -/
def g2d_sop (M : SL2) (b : ℂ) : ScOperator XX XX :=
  g2d_lin (g2d_sop1 J J₀ F hS hF hβ hc0 hc M 1) (g2d_sop1 J J₀ F hS hF hβ hc0 hc M Complex.I) b

local notation "SS" => g2d_sop J J₀ F hS hF hβ hc0 hc

theorem g2d_sop_core (M : SL2) (b : ℂ) (x : (XX) 0) : G1zaCore J F hS hF β c (SS M b 0 x) := by
  have h1 := g2d_op_core J F hS hF hβ hc0 hc hc0 hc (g1ya_sl_loc M⁻¹) (g2d_mul J₀ 1) x
  have h2 := g2d_op_core J F hS hF hβ hc0 hc hc0 hc (g1ya_sl_loc M⁻¹) (g2d_mul J₀ Complex.I) x
  exact g2d_core_add J F hS hF (g2d_core_smul J F hS hF b.re h1) (g2d_core_smul J F hS hF b.im h2)

theorem g2d_sop_H (M : SL2) (b : ℂ) (x : (XX) 0) (t : G1yaT) :
    HH (SS M b 0 x) t = g2d_mul J₀ b (HH x (g1yb_sl M⁻¹ t)) := by
  have h1 := g2d_op_H J F hS hF hβ hc0 hc hc0 hc (g1ya_sl_loc M⁻¹) (g2d_mul J₀ 1) x t
  have h2 := g2d_op_H J F hS hF hβ hc0 hc hc0 hc (g1ya_sl_loc M⁻¹) (g2d_mul J₀ Complex.I) x t
  have e : SS M b 0 x = b.re • g2d_sop1 J J₀ F hS hF hβ hc0 hc M 1 0 x +
      b.im • g2d_sop1 J J₀ F hS hF hβ hc0 hc M Complex.I 0 x := rfl
  rw [e, g2d_H_add, g2d_H_smul, g2d_H_smul, g2d_mul_eq]
  exact congrArg₂ (fun u v : E => b.re • u + b.im • v) h1 h2

theorem g2d_sop_H_sl (M : SL2) (b : ℂ) (x : (XX) 0) (t : G1yaT) :
    HH (SS M b 0 x) (g1yb_sl M t) = g2d_mul J₀ b (HH x t) := by
  have e : g1yb_sl M⁻¹ (g1yb_sl M t) = t := by
    rw [← g1yb_sl_mul, inv_mul_cancel, g1yb_sl_one]
  exact (g2d_sop_H J J₀ F hS hF hβ hc0 hc M b x _).trans
    (congrArg (fun y => g2d_mul J₀ b (HH x y)) e)

/-- `S` is determined by its reading. -/
theorem g2d_sop_eq {M : SL2} {b : ℂ} {x y : (XX) 0} (hy : G1zaCore J F hS hF β c y)
    (h : ∀ t, HH y t = g2d_mul J₀ b (HH x (g1yb_sl M⁻¹ t))) : SS M b 0 x = y :=
  g2d_H_ext J F hS hF hβ hc0 hc (g2d_sop_core J J₀ F hS hF hβ hc0 hc M b x) hy
    (funext fun t => (g2d_sop_H J J₀ F hS hF hβ hc0 hc M b x t).trans (h t).symm)

variable {J₀} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)

include hsq in
theorem g2d_sop_mul (M N : SL2) (b b' : ℂ) (x : (XX) 0) :
    SS M b 0 (SS N b' 0 x) = SS (M * N) (b * b') 0 x := by
  refine g2d_sop_eq J J₀ F hS hF hβ hc0 hc (g2d_sop_core J J₀ F hS hF hβ hc0 hc _ _ x) fun t => ?_
  rw [g2d_sop_H, g2d_sop_H, g2d_mul_mul hsq, mul_inv_rev, g1yb_sl_mul]

theorem g2d_sop_one {x : (XX) 0} (hx : G1zaCore J F hS hF β c x) : SS 1 1 0 x = x :=
  g2d_sop_eq J J₀ F hS hF hβ hc0 hc hx fun t => by
    rw [g2d_mul_one, inv_one, g1yb_sl_one]

include hsq in
theorem g2d_sop_inv {M : SL2} {b : ℂ} (hb : b ≠ 0) {x : (XX) 0} (hx : G1zaCore J F hS hF β c x) :
    SS M⁻¹ b⁻¹ 0 (SS M b 0 x) = x := by
  rw [g2d_sop_mul J F hS hF hβ hc0 hc hsq, inv_mul_cancel, inv_mul_cancel₀ hb]
  exact g2d_sop_one J F hS hF hβ hc0 hc hx

include hsq in
theorem g2d_sop_inv' {M : SL2} {b : ℂ} (hb : b ≠ 0) {x : (XX) 0} (hx : G1zaCore J F hS hF β c x) :
    SS M b 0 (SS M⁻¹ b⁻¹ 0 x) = x := by
  rw [g2d_sop_mul J F hS hF hβ hc0 hc hsq, mul_inv_cancel, mul_inv_cancel₀ hb]
  exact g2d_sop_one J F hS hF hβ hc0 hc hx

/-- **`(b, x) ↦ S_{z(b)} T_b x` is sc-smooth** for smooth `z` and an sc-smooth family `T`. -/
theorem g2d_sop_fam (M : SL2) {B : Set ℂ} (hB : IsOpen B) {z : ℂ → ℂ} (hz : ContDiffOn ℝ ∞ z B)
    {Z : ScBanach} {T : ℂ → ScOperator Z XX}
    (hT : IsScSmooth (E := (ScBanach.const ℂ).prod Z) (F := XX) (famDom Z B)
      fun p => T p.1 0 p.2) :
    IsScSmooth (E := (ScBanach.const ℂ).prod Z) (F := XX) (famDom Z B)
      fun p => (SS M (z p.1)).comp (T p.1) 0 p.2 := g2d_lin_fam _ _ hB hz hT

end Sop

/-! ## 3. The forms on the tori, and the isomorphisms `M ∈ SL₂(ℤ)` -/

section Ts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J₀ : E →L[ℝ] E)

/-- **The `(0,1)`-form on `T_τ` with value `v⁻¹ h` on `∂_s`.** -/
def g2dTs (τ : G1ybSh) (v : ℂ) (h : G1yaT → E) : G2dSig E :=
  ⟨g1yb_surf τ, g2d_ofVal J₀ (g1yb_surf τ) fun x => g2d_mul J₀ v⁻¹ (h x)⟩

variable {J₀} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)

include hsq in
theorem g2dTs_inj {τ : G1ybSh} {v : ℂ} (hv : v ≠ 0) {h h' : G1yaT → E}
    (e : g2dTs J₀ τ v h = g2dTs J₀ τ v h') : h = h' := by
  have h1 := g2d_ofVal_injective (J₀ := J₀) (g1yb_surf τ) (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  funext x
  have h2 := congrArg (g2d_mul J₀ v) (congrFun h1 x)
  rwa [g2d_mul_inv' hsq hv, g2d_mul_inv' hsq hv] at h2

variable {L : TorusLattice E} (T : G1yeFam L)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) (d : ℝ)

/-- **The forms over `M : Ψ(z) → Ψ(M z)`**: `M^* (v', h') = (v, h)` when
`h' ∘ M = v' c̄⁻¹ v⁻¹ h`, `c⁻¹ = p + q i τ`. -/
theorem g2dTs_rel (M : SL2) (z : T.Z) {v v' : ℂ} (hv' : v' ≠ 0) {h h' : G1yaT → E}
    (hh : ∀ x, h' (g1yb_sl M x) = g2d_mul J₀ (v' * conj (g1yb_den M (T.sh z).1) * v⁻¹) (h x)) :
    G2dRel (T.mor hsq hskew d M z) (g2dTs J₀ (T.sh z) v h) (g2dTs J₀ (T.sh (M • z)) v' h') := by
  refine ⟨g2d_ofVal J₀ (g1yb_surf (T.sh z)) fun x => g2d_mul J₀ v⁻¹ (h x),
    g2d_ofVal J₀ (g1yb_surf (T.sh (M • z))) fun x => g2d_mul J₀ v'⁻¹ (h' x), rfl, rfl, ?_⟩
  refine (g2d_pull_ofVal hsq M (T.sh_smul M z).symm _).trans (congrArg _ (funext fun x => ?_))
  have h1 : conj (g1yb_den M (T.sh z).1) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).2 (g1yb_den_ne M (T.sh z))
  refine (congrArg (fun y => g2d_mul J₀ (conj (g1yb_c M (T.sh z))) (g2d_mul J₀ v'⁻¹ y))
    (hh x)).trans ?_
  refine (g2d_mul_mul hsq _ _ _).symm.trans ((g2d_mul_mul hsq _ _ _).symm.trans ?_)
  refine congrArg (fun u : ℂ => g2d_mul J₀ u (h x)) ?_
  rw [g1yb_c, map_inv₀]
  field_simp

end Ts

/-! ## 4. The bundle over a torus chart -/

section Tor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ} (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ
local notation "HC" => gwIsoKP_a1_half hF hc1
local notation "HH" => g1za_H J F hS hF β hc0 (HC)
local notation "SS" => g2d_sop J J₀ F hS hF hβ hc0 (HC)
local notation "PC" => g1za_P J S j h0 hmono hS hF hβ c

include hc0 hc1 in
/-- The fibre at `c` is the core. -/
theorem g2d_mem_L (x : (XX) 0) : x ∈ gwIsoFB_L (FAM) c ↔ G1zaCore J F hS hF β c x :=
  (gwIsoFB_mem_L (FAM)).trans (g1za_core_iff J S j F hS hF hβ hc0 hc1 x)

include hc0 hc1 in
lemma g2dTor_P_core (x : (XX) 0) : G1zaCore J F hS hF β c ((PC) 0 x) :=
  (g1za_core_iff J S j F hS hF hβ hc0 hc1 _).1
    (gwIsoFI_proj_idem J S j hβ hF hS (gwIsoFD_formsDense J hF hS δ h0 hmono) hc1 x)

/-- **The action on `X`**: `S` on `X_c`, and the identity on the kernel of `P_c`. -/
def g2dTor_act (M : SL2) (b : ℂ) : ScOperator XX XX :=
  (SS M b).comp (PC) + (ScOperator.id XX + (ScOperator.smulOp XX (-1)).comp (PC))

local notation "AC" => g2dTor_act J (J₀ := J₀) S j F hS hF hβ hc0 hc1

lemma g2dTor_act_apply (M : SL2) (b : ℂ) (x : (XX) 0) :
    AC M b 0 x = SS M b 0 ((PC) 0 x) + (x - (PC) 0 x) := by
  change SS M b 0 ((PC) 0 x) + (x + (-1 : ℝ) • (PC) 0 x) = _
  rw [neg_one_smul, ← sub_eq_add_neg]

/-- On the fibre the action is `S`. -/
lemma g2dTor_act_core (M : SL2) (b : ℂ) {x : (XX) 0} (hx : G1zaCore J F hS hF β c x) :
    AC M b 0 x = SS M b 0 x := by
  have h := (g1za_core_iff J S j F hS hF hβ hc0 hc1 x).2 hx
  rw [g2dTor_act_apply, h, sub_self, add_zero]

lemma g2dTor_act_one (x : (XX) 0) : AC 1 1 0 x = x := by
  rw [g2dTor_act_apply, g2d_sop_one J F hS hF hβ hc0 (HC)
    (g2dTor_P_core J S j F hS hF hβ hc0 hc1 x), add_sub_cancel]

include hsq in
lemma g2dTor_act_mul (M N : SL2) (b b' : ℂ) (x : (XX) 0) :
    AC (M * N) (b * b') 0 x = AC M b 0 (AC N b' 0 x) := by
  have h1 : (PC) 0 (SS N b' 0 ((PC) 0 x)) = SS N b' 0 ((PC) 0 x) :=
    (g1za_core_iff J S j F hS hF hβ hc0 hc1 _).2 (g2d_sop_core J J₀ F hS hF hβ hc0 (HC) N b' _)
  have h2 : (PC) 0 ((PC) 0 x) = (PC) 0 x :=
    (g1za_core_iff J S j F hS hF hβ hc0 hc1 _).2 (g2dTor_P_core J S j F hS hF hβ hc0 hc1 x)
  have h3 : (PC) 0 (AC N b' 0 x) = SS N b' 0 ((PC) 0 x) := by
    rw [g2dTor_act_apply, map_add, map_sub, h1, h2, sub_self, add_zero]
  rw [g2dTor_act_apply J S j F hS hF hβ hc0 hc1 M b, h3, g2d_sop_mul J F hS hF hβ hc0 (HC) hsq,
    g2dTor_act_apply, g2dTor_act_apply]
  abel

variable {L : TorusLattice E} (T : G1yeFam L) {d : ℝ}
  {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 d)}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))

section One

variable {τ₀ : G1ybSh} {D : Set G1ybSh} (hD : G1ybIsSlice τ₀ D)
  (hOb : ∀ z, T.sh z ∈ D → T.Psi hsq hskew d z ∈ Ob) [Nonempty (T.OD D)]

/-- **The bundle over a torus chart**, with fibre `X_c`: `ξ` over `z` is the form on `T_τ`,
`τ = τ(z)`, with value `(\bar ν)⁻¹ H(ξ)` on `∂_s`, `ν = τ + \bar τ₀`. -/
def g2dTor : G2dCh (T.unif hsq hskew d hD hfin hOb) (FAM) where
  a _ := ULift.up ⟨c, hc1⟩
  a_smooth := g2d_toD (FAM) (g2d_smooth_const _ c)
  a_smul _ _ := rfl
  act := fun (g : G1yeFam.GD τ₀) => AC g.down.1 (g1yb_c g.down.1 τ₀)
  act_one ξ := by
    refine Eq.trans ?_ (g2dTor_act_one J (J₀ := J₀) S j F hS hF hβ hc0 hc1 ξ)
    exact congrArg (fun u : ℂ => AC 1 u 0 ξ) (g1yb_c_one τ₀)
  act_mul := fun (g h : G1yeFam.GD τ₀) ξ => by
    refine Eq.trans ?_ (g2dTor_act_mul J hsq S j F hS hF hβ hc0 hc1 _ _ _ _ ξ)
    have e := g1yb_c_mul g.down.1 h.down.1 τ₀
    rw [show h.down.1 • τ₀ = τ₀ from h.down.2] at e
    exact congrArg (fun u : ℂ => AC (g.down.1 * h.down.1) u 0 ξ) e
  act_mem := fun (g : G1yeFam.GD τ₀) q ξ hξ => by
    have h := (g2d_mem_L J S j F hS hF hβ hc0 hc1 ξ).1 hξ
    refine (g2d_mem_L J S j F hS hF hβ hc0 hc1 _).2 ?_
    exact (g2dTor_act_core J (J₀ := J₀) S j F hS hF hβ hc0 hc1 g.down.1
      (g1yb_c g.down.1 τ₀) h).symm ▸ g2d_sop_core J J₀ F hS hF hβ hc0 (HC) _ _ ξ
  sg := fun (z : T.OD D) ξ => g2dTs J₀ (T.sh z.1) (conj (g2d_nu τ₀ (T.sh z.1))) (HH ξ)
  sg_inj z ξ hξ η hη e :=
    g2d_H_ext J F hS hF hβ hc0 (HC) ((g2d_mem_L J S j F hS hF hβ hc0 hc1 ξ).1 hξ)
      ((g2d_mem_L J S j F hS hF hβ hc0 hc1 η).1 hη)
      (g2dTs_inj hsq ((map_ne_zero (starRingEnd ℂ)).2 (g2d_nu_ne _ _)) e)
  sg_rel := fun (g : G1yeFam.GD τ₀) (z : T.OD D) ξ hξ => by
    have h := (g2d_mem_L J S j F hS hF hβ hc0 hc1 ξ).1 hξ
    have e := g2dTor_act_core J (J₀ := J₀) S j F hS hF hβ hc0 hc1 g.down.1 (g1yb_c g.down.1 τ₀) h
    have hg : g.down.1 • τ₀ = τ₀ := g.down.2
    have R := g2dTs_rel hsq T hskew d g.down.1 z.1 (v := conj (g2d_nu τ₀ (T.sh z.1)))
      (v' := conj (g2d_nu τ₀ (T.sh (g.down.1 • z.1)))) (h := HH ξ)
      (h' := HH (AC g.down.1 (g1yb_c g.down.1 τ₀) 0 ξ))
      ((map_ne_zero (starRingEnd ℂ)).2 (g2d_nu_ne _ _)) fun x => ?_
    · exact R
    refine (congrArg (fun y => HH y (g1yb_sl g.down.1 x)) e).trans ?_
    refine (g2d_sop_H_sl J J₀ F hS hF hβ hc0 (HC) _ _ ξ x).trans ?_
    refine congrArg (fun u : ℂ => g2d_mul J₀ u (HH ξ x)) ?_
    have h1 : conj (g1yb_den g.down.1 (T.sh z.1).1) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).2 (g1yb_den_ne _ _)
    have h2 : conj (g2d_nu τ₀ (T.sh z.1)) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 (g2d_nu_ne _ _)
    have h4 : conj (g1yb_c g.down.1 (T.sh z.1)) = (conj (g1yb_den g.down.1 (T.sh z.1).1))⁻¹ :=
      map_inv₀ _ _
    rw [T.sh_smul, g2d_nu_factor hg (T.sh z.1), h4]
    field_simp

local notation "CT" => g2dTor J hsq hskew S j F hS hF hβ hc0 hc1 T hfin hD hOb

/-- **The action of the stabilizer: `H(A ∗ ξ) = c(A, τ₀) · H(ξ) ∘ A⁻¹`** on the fibre `X_c`. -/
theorem g2dTor_act_H (g : G1yeFam.GD τ₀) {ξ : (XX) 0} (hξ : ξ ∈ gwIsoFB_L (FAM) c) (t : G1yaT) :
    HH ((CT).act g 0 ξ) t =
      g2d_mul J₀ (g1yb_c g.down.1 τ₀) (HH ξ (g1yb_sl g.down.1⁻¹ t)) := by
  have h := (g2d_mem_L J S j F hS hF hβ hc0 hc1 ξ).1 hξ
  refine (congrArg (fun y => HH y t)
    (g2dTor_act_core J (J₀ := J₀) S j F hS hF hβ hc0 hc1 _ _ h)).trans ?_
  exact g2d_sop_H J J₀ F hS hF hβ hc0 (HC) _ _ ξ t

end One

/-! ## 5. The transitions between torus charts -/

/-- The factor of the push-forward along `M` from the torus chart at `τ₁` to the one at `τ₂`, as a
function of `τ`: `\bar ν_{τ₂}(M τ) \bar c(M, τ)⁻¹ / \bar ν_{τ₁}(τ)`. -/
def g2d_fac (τ₂ : G1ybSh) (M : SL2) (w : ℂ → ℂ) (t : ℂ) : ℂ :=
  conj (g1yb_actC M t + conj τ₂.1) * conj (g1yb_den M t) * (w t)⁻¹

lemma g2d_actC_contDiffOn (M : SL2) : ContDiffOn ℝ ∞ (g1yb_actC M) {t : ℂ | 0 < t.re} := by
  have h1 : ContDiffOn ℝ ∞ (g1yb_den M) {t : ℂ | 0 < t.re} := by
    unfold g1yb_den
    fun_prop
  have h2 : ContDiffOn ℝ ∞ (fun t : ℂ => (M.1 1 1 : ℂ) * t - (M.1 1 0 : ℂ) * Complex.I)
      {t : ℂ | 0 < t.re} := by fun_prop
  exact (h2.mul (h1.inv fun t ht => g1yb_den_ne' M ht)).congr fun t _ => div_eq_mul_inv _ _

theorem g2d_fac_contDiffOn (τ₂ : G1ybSh) (M : SL2) {w : ℂ → ℂ}
    (hw : ContDiffOn ℝ ∞ w {t : ℂ | 0 < t.re}) (hw0 : ∀ t : ℂ, 0 < t.re → w t ≠ 0) :
    ContDiffOn ℝ ∞ (g2d_fac τ₂ M w) {t : ℂ | 0 < t.re} := by
  have hc : ContDiff ℝ ∞ (starRingEnd ℂ) := Complex.conjCLE.contDiff
  have h1 : ContDiffOn ℝ ∞ (g1yb_den M) {t : ℂ | 0 < t.re} := by
    unfold g1yb_den
    fun_prop
  exact ((hc.comp_contDiffOn ((g2d_actC_contDiffOn M).add contDiffOn_const)).mul
    (hc.comp_contDiffOn h1)).mul (hw.inv fun t ht => hw0 t ht)

lemma g2d_fac_ne (τ₂ : G1ybSh) (M : SL2) {w : ℂ → ℂ} (τ : G1ybSh) (hw0 : w τ.1 ≠ 0) :
    g2d_fac τ₂ M w τ.1 ≠ 0 := by
  have h := g2d_nu_ne τ₂ (M • τ)
  rw [g2d_nu, g1yb_act_val] at h
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 h)
    ((map_ne_zero (starRingEnd ℂ)).2 (g1yb_den_ne M τ))) (inv_ne_zero hw0)

section Two

variable {τ₁ τ₂ : G1ybSh} {D₁ D₂ : Set G1ybSh} (hD₁ : G1ybIsSlice τ₁ D₁)
  (hD₂ : G1ybIsSlice τ₂ D₂) (hOb₁ : ∀ z, T.sh z ∈ D₁ → T.Psi hsq hskew d z ∈ Ob)
  (hOb₂ : ∀ z, T.sh z ∈ D₂ → T.Psi hsq hskew d z ∈ Ob) [Nonempty (T.OD D₁)] [Nonempty (T.OD D₂)]
  (hsh : T.P.IsScSmoothMap (g2dSc (ScBanach.const ℂ)) fun z => (T.sh z).1)

/-- **The operators over the transition `z ↦ M z`** between two torus charts, on the forms of any
source with value `v⁻¹ H(ξ)`. -/
theorem g2dTor_ops {τ₂ : G1ybSh} {M : SL2} {w : ℂ → ℂ}
    {z : T.Z} {ξ : (XX) 0} :
    G2dRel (T.mor hsq hskew d M z) (g2dTs J₀ (T.sh z) (w (T.sh z).1) (HH ξ))
      (g2dTs J₀ (T.sh (M • z)) (conj (g2d_nu τ₂ (T.sh (M • z))))
        (HH (SS M (g2d_fac τ₂ M w (T.sh z).1) 0 ξ))) := by
  refine g2dTs_rel hsq T hskew d M z ((map_ne_zero (starRingEnd ℂ)).2 (g2d_nu_ne _ _)) fun x => ?_
  refine (g2d_sop_H_sl J J₀ F hS hF hβ hc0 (HC) _ _ ξ x).trans ?_
  refine congrArg (fun u : ℂ => g2d_mul J₀ u (HH ξ x)) ?_
  rw [g2d_nu, T.sh_smul, g1yb_act_val]
  rfl

local notation "CA" =>
  g2dTor (h0 := h0) (hmono := hmono) J hsq hskew S j F hS hF hβ hc0 hc1 T hfin hD₁ hOb₁
local notation "CB" =>
  g2dTor (h0 := h0) (hmono := hmono) J hsq hskew S j F hS hF hβ hc0 hc1 T hfin hD₂ hOb₂

/-- `S_b` and its inverse are operators over the transition given by `M`. -/
theorem g2dTor_trOps (M : SL2) (z : T.OD D₁) (hz : M • z.1 ∈ T.OD D₂) {b : ℂ}
    (hb : b = g2d_fac τ₂ M (fun t => conj (t + conj τ₁.1)) (T.sh z.1).1) :
    G2dOps (CA) (CB) (T.trMat hsq hskew d hfin hD₁ hD₂ hOb₁ hOb₂ M z hz) (SS M b) (SS M⁻¹ b⁻¹) := by
  have hb0 : b ≠ 0 := by
    rw [hb]
    exact g2d_fac_ne τ₂ M _ ((map_ne_zero (starRingEnd ℂ)).2 (g2d_nu_ne τ₁ (T.sh z.1)))
  refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · have hξ' := (g2d_mem_L J S j F hS hF hβ hc0 hc1 ξ).1 hξ
    refine ⟨(g2d_mem_L J S j F hS hF hβ hc0 hc1 _).2 (g2d_sop_core J J₀ F hS hF hβ hc0 (HC) _ _ _),
      g2d_sop_inv J F hS hF hβ hc0 (HC) hsq hb0 hξ', ?_⟩
    have R := g2dTor_ops J hsq hskew F hS hF hβ hc0 hc1 T (d := d) (τ₂ := τ₂) (M := M)
      (w := fun t => conj (t + conj τ₁.1)) (z := z.1) (ξ := ξ)
    rw [← hb] at R
    exact R
  · have hξ' := (g2d_mem_L J S j F hS hF hβ hc0 hc1 ξ).1 hξ
    exact ⟨(g2d_mem_L J S j F hS hF hβ hc0 hc1 _).2
      (g2d_sop_core J J₀ F hS hF hβ hc0 (HC) _ _ _),
      g2d_sop_inv' J F hS hF hβ hc0 (HC) hsq hb0 hξ'⟩

/-- The base of the transition `z ↦ M z`. -/
theorem g2dTor_base (h : (T.unif hsq hskew d hD₁ hfin hOb₁).Trans
    (T.unif hsq hskew d hD₂ hfin hOb₂)) :
    ∃ (M : SL2) (U : Set (T.OD D₁)) (U' : Set (T.OD D₂)) (f : T.OD D₁ → T.OD D₂)
      (g : T.OD D₂ → T.OD D₁), (show T.OD D₁ from h.src) ∈ U ∧
      (T.unif hsq hskew d hD₁ hfin hOb₁).P.IsScDiffeoOn
        (T.unif hsq hskew d hD₂ hfin hOb₂).P f g U U' ∧
      ∀ z ∈ U, ∃ hz : M • z.1 ∈ T.OD D₂, f z = ⟨M • z.1, hz⟩ := by
  obtain ⟨M, hM, -⟩ := T.exists_mat hsq hskew d hfin hD₁ hD₂ hOb₁ hOb₂ h
  have d1 := MPolyfold.isScDiffeoOn_subtypeVal (P := T.P) (T.isOpen_OD hD₁)
  have d2 := MPolyfold.isScDiffeoOn_subtypeVal (P := T.P) (T.isOpen_OD hD₂)
  have dM : T.P.IsScDiffeoOn T.P (fun z => M • z) (fun z => M⁻¹ • z) univ univ :=
    ⟨T.smooth M, T.smooth M⁻¹, mapsTo_univ _ _, mapsTo_univ _ _,
      fun z _ => inv_smul_smul M z, fun z _ => smul_inv_smul M z⟩
  have dd := (d1.comp_inter dM).comp_inter d2.symm
  have hmem : ∀ z : T.OD D₁, z ∈ (univ ∩ Subtype.val ⁻¹' univ) ∩
      ((fun z => M • z) ∘ Subtype.val) ⁻¹' (T.OD D₂) ↔ M • z.1 ∈ T.OD D₂ := fun z =>
    ⟨fun h => h.2, fun h => ⟨⟨mem_univ _, mem_univ _⟩, h⟩⟩
  refine ⟨M, _, _, _, _, (hmem _).2 ?_, dd, fun z hz => ?_⟩
  · rw [hM]
    exact (show T.OD D₂ from h.tgt).2
  · have hz' := (hmem z).1 hz
    exact ⟨hz', MPolyfold.openRetraction_of_mem hz'⟩

include hsh in
/-- **The local condition between two torus charts**: `(z, ξ) ↦ (M z, S ξ)`,
`H(S ξ) = b(τ(z)) H(ξ) ∘ M⁻¹`. -/
theorem g2dTor_loc : G2dLoc (CA) (CB) := by
  intro h
  obtain ⟨M, U, U', f, g, hU, dd, hf⟩ := g2dTor_base hsq hskew T hfin hD₁ hD₂ hOb₁ hOb₂ h
  have hB : IsOpen {t : ℂ | 0 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have hw : ContDiffOn ℝ ∞ (fun t : ℂ => conj (t + conj τ₁.1)) {t : ℂ | 0 < t.re} :=
    (Complex.conjCLE.contDiff.comp (contDiff_id.add contDiff_const)).contDiffOn
  have hw0 : ∀ t : ℂ, 0 < t.re → conj (t + conj τ₁.1) ≠ 0 := fun t ht =>
    (map_ne_zero (starRingEnd ℂ)).2 (g2d_nu_ne τ₁ ⟨t, ht⟩)
  have hz := g2d_fac_contDiffOn τ₂ M hw hw0
  have hid : IsScSmooth (E := (ScBanach.const ℂ).prod XX) (F := XX)
      (famDom XX {t : ℂ | 0 < t.re}) fun p => (fun _ : ℂ => ScOperator.id XX) p.1 0 p.2 :=
    g1za_smooth_of_fam hB fun n => isScFam_const n _ _
  have s1 := g2d_sop_fam J (J₀ := J₀) F hS hF hβ hc0 (HC) M hB hz
    (T := fun _ => ScOperator.id XX) hid
  have s2 := g2d_sop_fam J (J₀ := J₀) F hS hF hβ hc0 (HC) M⁻¹ hB
    (hz.inv fun t ht => g2d_fac_ne τ₂ M ⟨t, ht⟩ (hw0 t ht))
    (T := fun _ => ScOperator.id XX) hid
  have s3 : ContinuousOn (fun z : T.OD D₁ => g1ye_lamM (T.mor hsq hskew d M z.1)) U :=
    ((T.continuous_lamM hsq hskew d M).comp continuous_subtype_val).continuousOn
  have s4 := (hsh.comp (MPolyfold.isScSmoothMap_subtypeVal (T.isOpen_OD hD₁))).mono
    dd.isScSmoothOn.isOpen (subset_univ _)
  let w : ℂ → ℂ := fun t => conj (t + conj τ₁.1)
  refine ⟨U, U', f, g, fun z : T.OD D₁ => g1ye_lamM (T.mor hsq hskew d M z.1),
    fun z : T.OD D₁ => (T.sh z.1).1, {t : ℂ | 0 < t.re}, fun t => SS M (g2d_fac τ₂ M w t),
    fun t => SS M⁻¹ (g2d_fac τ₂ M w t)⁻¹, hU, dd, s3, s4, hB, fun z _ => (T.sh _).2, s1, s2,
    fun z hz => ?_⟩
  obtain ⟨hz', e⟩ := hf z hz
  exact ⟨T.trMat hsq hskew d hfin hD₁ hD₂ hOb₁ hOb₂ M z hz', rfl, e.symm, rfl,
    g2dTor_trOps J hsq hskew S j F hS hF hβ hc0 hc1 T hfin hD₁ hD₂ hOb₁ hOb₂ M z hz' rfl⟩

end Two

end Tor

end GWMemoir
