import GWMemoir.G2B5
import GWMemoir.G1ZA5
import GWMemoir.G1YB3

/-!
# `D_τ` on the fibres `K_*`, `X_*` of the torus chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 61–70), §4.1
(pp. 102–121), at the self-node of `sphereNode` along the constant map `0` into `Q = E`.  The
reference value is `c = a_*`, `0 < |c| < a₁`.

* `g2b_GK`, **`g2b_rdK`**: the sc-Banach space `K_c` (`GWMemoir.g1ya_K`), read through
  `w ↦ ⊕_c η_w` on `S¹ × S¹`, is the space of maps `S¹ × S¹ → E` with levels `H^{3+m}`.
* `g2b_HX`, **`g2b_rdX`**: the sc-Banach space `X_c` (`GWMemoir.g1za_XK`), read through
  `x ↦ ⊕̂_c f(x)`, the coefficient of `dζ̄` of the glued form, that is its value on `∂_s` in the
  flat coordinate `ζ = s + it` (`GWMemoir.g1za_H`), is the space of maps with levels `H^{2+m}`.
* **`g2b_Dt`**: `D_τ : K_c → X_c` as an sc-operator; `g2b_Dt_rd`, **`g2b_Dt_pi`**: the reading of
  `D_τ w` is `½ (∂_s + J₀ ∂_t)` of `⊕_c η_w ∘ π_τ`, `J₀ = J(0)`.
* `g2b_Dt_isScFredholm`, `g2b_Dt_isRegularizing`, `g2b_Dt_scIndex`, `g2b_Dt_isScSmooth`,
  **`g2b_Dt_prop_4_7_section`**, **`g2b_Dt_chartProps`**, **`g2b_Dt_fillerIndex`**: the statements
  of `GWMemoir.G2B4`, `GWMemoir.G2B5` on `{Re τ > 0} × K_c`.

## Comparison with the torus chart

The torus chart `𝒯` (`GWMemoir.g1ya_torPoly`) is the core of the splicing with the constant
projection `π_c` in `ℂ ⊕ H^{3,δ₀}_c`, and the strong bundle over it is the image of
`g1za_RT : ((τ, w), ξ) ↦ ((τ, π_c w), Π_c ξ)`.

* `g2b_toK`, `g2b_ofK`, **`g2b_tor_isScDiffeoOn`**: `(τ, w) ↦ (τ, w)` is an sc-diffeomorphism from
  `𝒯` onto the open set `{Re τ > 0} × K_c` of `ℂ ⊕ K_c`.
* `g2b_bI`, `g2b_bP`, **`g2b_bI_isStrongBundleMap`**, **`g2b_bP_isStrongBundleMap`**,
  `g2b_bP_bI`, `g2b_bI_bP`: the inclusion of `({Re τ > 0} × K_c) ◁ X_c` and the projection onto it
  are strong bundle maps, with `P ∘ I = 1` and `I ∘ P = g1za_RT`; so the two local strong bundles
  are isomorphic, and no filling is needed over `{Re τ > 0} × K_c`.
* **`g2b_witness`**: an almost complex structure, an atlas, weights and a neck with all the
  hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

open Neck

section KX

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "hc" => gwIsoKP_a1_half hF hc1
local notation "KK" => g1ya_K S j hD hS hF hδ0 hβ hc0 hc1
local notation "XK" => g1za_XK J S j h0 hmono hS hF hβ hc1

/-- **`w ↦ ⊕_c η_w` on `K_c`.** -/
def g2b_GK : (KK) 0 →ₗ[ℝ] (G1yaT → E) where
  toFun w := g1ya_G hD β hc0 (hc) w.1
  map_add' x y := map_add (g1ya_G hD β hc0 (hc)) x.1 y.1
  map_smul' r x := map_smul (g1ya_G hD β hc0 (hc)) r x.1

lemma g2b_GK_apply (w : (KK) 0) :
    g2b_GK S j hD hS hF hδ0 hβ hc0 hc1 w = g1ya_G hD β hc0 (hc) w.1 := rfl

lemma g2b_K_mem (w : (KK) 0) : gwIsoLS_proj S j hβ hF hD c w.1 = w.1 :=
  (gwIsoIC_mem_fib S j hD hF hβ _).1 w.2

/-- **`K_c` is the space of maps `S¹ × S¹ → E` with levels `H^{3+m}`**, through `w ↦ ⊕_c η_w`. -/
theorem g2b_rdK : G2bRd KK 3 (g2b_GK S j hD hS hF hδ0 hβ hc0 hc1) where
  inj w w' h := Subtype.ext (g1ya_G_inj S j hD hS hF hδ0 hβ hc0 hc1
    (g2b_K_mem S j hD hS hF hδ0 hβ hc0 hc1 w) (g2b_K_mem S j hD hS hF hδ0 hβ hc0 hc1 w') h)
  cont t := (g1ya_G_continuous hD hc0 (hc) t).comp continuous_subtype_val
  lvl m w := g1ya_G_mem_lvl hD hS hF hβ hc0 hc1
    ((ScBanach.ofSubspace_mem_range_toBase_iff
      (g1ya_fib_isScSubspace S j hD hS hF hδ0 hβ hc0 hc1)).1 ⟨w, rfl⟩)
  ex m f hf := by
    obtain ⟨v, hv, he⟩ := g1ya_G_exists S j hD hS hF hδ0 hβ hc0 hc1
      (g2b_Hk_mono (Nat.le_add_right 3 m) hf)
    have hl := (g1ya_G_lvl_iff S j hD hS hF hδ0 hβ hc0 hc1 m hv).2 (by rw [he]; exact hf)
    let v' : (KK) 0 := ⟨v, (gwIsoIC_mem_fib S j hD hF hβ _).2 hv⟩
    obtain ⟨w, hw⟩ := (ScBanach.ofSubspace_mem_range_toBase_iff
      (g1ya_fib_isScSubspace S j hD hS hF hδ0 hβ hc0 hc1) (x := v')).2 hl
    exact ⟨w, by rw [show (KK).toBase m w = v' from hw]; exact he⟩

/-- **`x ↦ ⊕̂_c f(x)` on `X_c`**, the coefficient of `dζ̄` on `S¹ × S¹`. -/
def g2b_HX : (XK) 0 →ₗ[ℝ] (G1yaT → E) where
  toFun x := g1za_H J F hS hF β hc0 (hc) x.1
  map_add' x y := by
    funext t
    obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective (gwIsoT_P c) t
    exact congrFun (map_add (g1za_L J F hS hF β hc0 (hc)) x.1 y.1) ζ
  map_smul' r x := by
    funext t
    obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective (gwIsoT_P c) t
    exact congrFun (map_smul (g1za_L J F hS hF β hc0 (hc)) r x.1) ζ

lemma g2b_HX_apply (x : (XK) 0) :
    g2b_HX J S j F hS hF hβ hc0 hc1 x = g1za_H J F hS hF β hc0 (hc) x.1 := rfl

include hc0 in
lemma g2b_X_mem (x : (XK) 0) : G1zaCore J F hS hF β c x.1 :=
  (g1za_core_iff J S j F hS hF hβ hc0 hc1 _).1 ((g1za_mem_fib J S j hS hF hβ hc1).1 x.2)

/-- **`X_c` is the space of maps `S¹ × S¹ → E` with levels `H^{2+m}`**, through the coefficient of
`dζ̄` of the glued form. -/
theorem g2b_rdX : G2bRd XK 2 (g2b_HX J S j F hS hF hβ hc0 hc1) where
  inj x x' h := Subtype.ext (g1za_core_ext J F hS hF hβ hc0 (hc)
    (g2b_X_mem J S j F hS hF hβ hc0 hc1 x) (g2b_X_mem J S j F hS hF hβ hc0 hc1 x')
    (funext fun ζ => congrFun h (gwIsoT_pi (gwIsoT_P c) ζ)))
  cont t := by
    obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective (gwIsoT_P c) t
    exact ((g1za_per_lift J F hS hF hβ hc0 (hc)).cont ζ).comp continuous_subtype_val
  lvl m x := by
    obtain ⟨y, hy⟩ := (ScBanach.ofSubspace_mem_range_toBase_iff
      (g1za_fib_isScSubspace J S j hS hF hβ hc1)).1 ⟨x, rfl⟩
    refine (g1ya_Hk_iff_pi (gwIsoT_P c) _).2 fun ζ => ?_
    have h := (g1za_per_lift J F hS hF hβ hc0 (hc) (δ := δ) (h0 := h0) (hmono := hmono)).lvl m y ζ
    rw [hy] at h
    exact h
  ex m f hf := by
    set H : ℂ → E := fun ζ => f (g1ya_mk (gwIsoT_uv (gwIsoT_P c) ζ)) with hH
    have hHi : ∀ ζ d, gwIsoT_pi (gwIsoT_P c) d = 0 → H (ζ + d) = H ζ := fun ζ d hd => by
      change f (gwIsoT_pi (gwIsoT_P c) (ζ + d)) = f (gwIsoT_pi (gwIsoT_P c) ζ)
      rw [map_add, hd, add_zero]
    have hper : ∀ ζ (n : ℤ), H (ζ + n * Complex.I) = H ζ := fun ζ n =>
      hHi ζ _ (gwIsoIS_pi_intI n)
    have hl := g1za_len_nonneg hc0 (hc)
    have hmem : g1za_spl (g1za_cut (gwIsoIS_m β (glLength c)) H) ∈
        g1za_cdom (glLength c / 2 + 2) (2 + m) := by
      refine g1za_spl_mem (fun ζ n => g1za_cut_per hper ζ n) (fun ζ => ?_) fun ζ hζ => ?_
      · exact ((g1ya_Hk_iff_pi (gwIsoT_P c) f).1 hf ζ).smul
          (h := fun ζ : ℂ => gwIsoIS_m β (glLength c) ζ.re)
          (Eventually.of_forall fun _ => ((g1za_m_contDiff hβ (glLength c)).comp
            Complex.reCLM.contDiff).contDiffAt)
      · rw [g1za_cut, gwIsoQR_m_zero hβ hl hζ, zero_smul]
    obtain ⟨x, hx⟩ := g1za_f_exists J F hS hF hmem (δ := δ) (h0 := h0) (hmono := hmono)
    obtain ⟨h1, h2⟩ := g1za_spl_lift J F hS hF hβ hc0 (hc) hHi hx
    let x' : (XK) 0 := ⟨(XX).toBase m x, (g1za_mem_fib J S j hS hF hβ hc1).2
      ((g1za_core_iff J S j F hS hF hβ hc0 hc1 _).2 h1)⟩
    obtain ⟨w, hw⟩ := (ScBanach.ofSubspace_mem_range_toBase_iff
      (g1za_fib_isScSubspace J S j hS hF hβ hc1) (x := x')).2 ⟨x, rfl⟩
    refine ⟨w, ?_⟩
    rw [show (XK).toBase m w = x' from hw]
    funext t
    obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective (gwIsoT_P c) t
    exact congrFun h2 ζ

/-! ## 2. The operator `D_τ : K_c → X_c` -/

variable {J} in
lemma g2b_sq (x v : E) : J.J x (J.J x v) = -v := by
  have := DFunLike.congr_fun (J.sq x) v
  simpa using this

local notation "RK" => g2b_rdK S j hD hS hF hδ0 hβ hc0 hc1
local notation "RX" => g2b_rdX J S j F hS hF hβ hc0 hc1

/-- **`D_τ : K_c → X_c`**, `w ↦` the `dζ̄` coefficient of `∂̄_{J₀}(⊕_c η_w)` on the torus of shape
`τ`, `J₀ = J(0)`. -/
def g2b_Dt (τ : ℂ) : ScOperator KK XK := g2b_op (RK) (RX) (J.J 0) τ

/-- **The reading of `D_τ w`** on every level: a combination of `∂_p`, `∂_q`. -/
theorem g2b_Dt_rd (τ : ℂ) (m : ℕ) (w : (KK) m) :
    g2b_HX J S j F hS hF hβ hc0 hc1
        ((XK).toBase m (g2b_Dt J S j F hD hS hF hδ0 hβ hc0 hc1 τ m w)) =
      g2b_dbar τ (J.J 0) (g2b_GK S j hD hS hF hδ0 hβ hc0 hc1 ((KK).toBase m w)) :=
  g2b_op_rd _ _ _ τ m w

/-- **`D_τ w` in the flat coordinate `ζ = s + it` of the torus of shape `τ`** is
`½ (∂_s + J₀ ∂_t)(⊕_c η_w ∘ π_τ)`. -/
theorem g2b_Dt_pi (τ : ℂ) (w : (KK) 0) (ζ : ℂ) :
    g1za_H J F hS hF β hc0 (hc) (g2b_Dt J S j F hD hS hF hδ0 hβ hc0 hc1 τ 0 w).1 (g1ya_pi τ ζ) =
      (1 / 2 : ℝ) • (fderiv ℝ (fun ζ => g1ya_G hD β hc0 (hc) w.1 (g1ya_pi τ ζ)) ζ 1 +
        J.J 0 (fderiv ℝ (fun ζ => g1ya_G hD β hc0 (hc) w.1 (g1ya_pi τ ζ)) ζ Complex.I)) := by
  rw [← g2b_GK_apply S j hD hS hF hδ0 hβ hc0 hc1 w, ← g2b_dbar_pi τ (J.J 0) ((RK).c1 le_rfl w) ζ]
  exact congrFun (g2b_Dt_rd J S j F hD hS hF hδ0 hβ hc0 hc1 τ 0 w) _

section Re

variable {τ : ℂ} (hτ : 0 < τ.re)

include hτ in
/-- **`D_τ` is sc-Fredholm.** -/
theorem g2b_Dt_isScFredholm : IsScFredholm (g2b_Dt J S j F hD hS hF hδ0 hβ hc0 hc1 τ) :=
  g2b_isScFredholm hτ (RK) (RX) (J.J 0) (g2b_sq 0)

include hτ in
/-- **`D_τ` is regularizing.** -/
theorem g2b_Dt_isRegularizing : (g2b_Dt J S j F hD hS hF hδ0 hβ hc0 hc1 τ).IsRegularizing :=
  g2b_isRegularizing hτ (RK) (RX) (J.J 0) (g2b_sq 0)

include hτ in
/-- **The index of `D_τ` is `0`.** -/
theorem g2b_Dt_scIndex : scIndex (g2b_Dt J S j F hD hS hF hδ0 hβ hc0 hc1 τ) = 0 :=
  g2b_scIndex hτ (RK) (RX) (J.J 0) (g2b_sq 0)

end Re

attribute [local irreducible] g1ya_K g1za_XK

/-- **The section `(τ, w) ↦ D_τ w`** over `{Re τ > 0} × K_c`. -/
def g2b_DtS : (parDom ℂ KK) 0 → (XK) 0 := fun x => g2b_Dt J S j F hD hS hF hδ0 hβ hc0 hc1 x.1 0 x.2

/-- **`(τ, w) ↦ D_τ w` is sc-smooth** on `{Re τ > 0} × K_c`. -/
theorem g2b_Dt_isScSmooth :
    IsScSmooth (g2b_dom (KK)) (g2b_DtS J S j F hD hS hF hδ0 hβ hc0 hc1) :=
  g2b_sec_isScSmooth (RK) (RX) (J.J 0)

/-- **Memoir Proposition 4.7 for `(τ, w) ↦ D_τ w`** over `{Re τ > 0} × K_c`: sc-smooth and
regularizing. -/
theorem g2b_Dt_prop_4_7_section (u₀ : g2b_dom (KK)) :
    Prop_4_7_section
      (LocalBundle.bundle (XK) (relOpen_of_isOpen (g2b_isOpen_dom (Y := KK))) u₀)
      (LocalBundle.sec (g2b_DtS J S j F hD hS hF hδ0 hβ hc0 hc1)) :=
  g2b_prop_4_7_section (RK) (RX) (J.J 0) (g2b_sq 0) u₀

/-- **Propositions 4.7, 4.23, 4.25 (`ChartProps`) for `(τ, w) ↦ D_τ w`** at every smooth point of
`{Re τ > 0} × K_c`. -/
theorem g2b_Dt_chartProps (u₀ x : g2b_dom (KK))
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen g2b_isOpen_dom) u₀).smoothSet) :
    ChartProps (B := LocalBundle.bundle (XK) (relOpen_of_isOpen (g2b_isOpen_dom (Y := KK))) u₀)
      (LocalBundle.sec (g2b_DtS J S j F hD hS hF hδ0 hβ hc0 hc1)) x :=
  g2b_chartProps (RK) (RX) (J.J 0) (g2b_sq 0) u₀ x hx

/-- **The index of `(τ, w) ↦ D_τ w` is `2`** at every smooth point. -/
theorem g2b_Dt_fillerIndex (u₀ x : g2b_dom (KK))
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen g2b_isOpen_dom) u₀).smoothSet) :
    Index46FFillerIndex
      (LocalBundle.bundle (XK) (relOpen_of_isOpen (g2b_isOpen_dom (Y := KK))) u₀)
      (LocalBundle.sec (g2b_DtS J S j F hD hS hF hδ0 hβ hc0 hc1)) x 2 :=
  g2b_fillerIndex (RK) (RX) (J.J 0) (g2b_sq 0) u₀ x hx

/-- **`(τ, w) ↦ D_τ w` is an sc-Fredholm section with tame germs.** -/
theorem g2b_Dt_isScFredholmSectionTame (u₀ : g2b_dom (KK)) :
    (LocalBundle.bundle (XK)
        (relOpen_of_isOpen (g2b_isOpen_dom (Y := KK))) u₀).IsScFredholmSection
        (LocalBundle.sec (g2b_DtS J S j F hD hS hF hδ0 hβ hc0 hc1)) ∧
      (LocalBundle.bundle (XK)
        (relOpen_of_isOpen (g2b_isOpen_dom (Y := KK))) u₀).IsScFredholmSectionTame
        (LocalBundle.sec (g2b_DtS J S j F hD hS hF hδ0 hβ hc0 hc1)) :=
  g2b_isScFredholmSectionTame (RK) (RX) (J.J 0) (g2b_sq 0) u₀

end KX

/-! ## 3. Sc-subspaces which are images of projections -/

section Sub

variable {X Y : ScBanach} {A : Submodule ℝ (X 0)} (hA : X.IsScSubspace A)

/-- The inclusion of an sc-subspace. -/
def g2b_inc : ScOperator (X.ofSubspace hA) X where
  lvl m := (X.levelSub A m).subtypeL
  incl_comm _ _ := rfl

lemma g2b_inc_apply (x : (X.ofSubspace hA) 0) : g2b_inc hA 0 x = x.1 := rfl

/-- An sc-operator with values in an sc-subspace. -/
def g2b_cod (T : ScOperator Y X) (hT : ∀ x, T 0 x ∈ A) : ScOperator Y (X.ofSubspace hA) where
  lvl n := (T n).codRestrict (X.levelSub A n) fun x => by
    rw [ScBanach.mem_levelSub, T.toBase_comm]
    exact hT _
  incl_comm n x := Subtype.ext (T.incl_comm n x)

lemma g2b_cod_apply (T : ScOperator Y X) (hT : ∀ x, T 0 x ∈ A) (y : Y 0) :
    (g2b_cod hA T hT 0 y).1 = T 0 y := rfl

/-- `(τ, w) ↦ (τ, T w)`. -/
def g2b_par (T : ScOperator X Y) : ScOperator (parDom ℂ X) (parDom ℂ Y) where
  lvl m := (ContinuousLinearMap.id ℝ ℂ).prodMap (T m)
  incl_comm m x := Prod.ext rfl (T.incl_comm m x.2)

lemma g2b_par_apply (T : ScOperator X Y) (x : (parDom ℂ X) 0) :
    g2b_par T 0 x = (x.1, T 0 x.2) := rfl

/-- `((τ, w), ξ) ↦ ((τ, T w), T' ξ)` is a strong bundle map over `Re τ > 0`. -/
theorem g2b_par_isStrongBundleMap {X' Y' : ScBanach} (T : ScOperator X Y) (T' : ScOperator X' Y') :
    IsStrongBundleMap (E := parDom ℂ X) (F := X') (E' := parDom ℂ Y) (F' := Y')
      (g2b_dom X) (g2b_dom Y) fun p => (g2b_par T 0 p.1, T' 0 p.2) := by
  have hU := (relOpen_of_isOpen (g2b_isOpen_dom (Y := X))).isScDomain
  refine g1za_isStrongBundleMap (B := (univ : Set ℂ)) isOpen_univ g2b_isOpen_dom
    ((g2b_par T).isScSmooth hU) (fun p hp => hp) (q := fun p => p.1)
    (((ScBanach.const ℂ).prodFstOp X).isScSmooth hU) (mapsTo_univ _ _) (T := fun _ => T') ?_
  exact (T'.comp ((ScBanach.const ℂ).prodSndOp X')).isScSmooth (isScDomain_famDom isOpen_univ)

end Sub

/-! ## 4. Comparison with the torus chart and its strong bundle -/

section Compare

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "KK" => g1ya_K S j hD hS hF hδ0 hβ hc0 hc1
local notation "XK" => g1za_XK J S j h0 hmono hS hF hβ hc1
local notation "HFD" => gwIsoFD_formsDense J hF hS δ h0 hmono

/-- The inclusion `K_c → H^{3,δ₀}_c`. -/
def g2b_iK : ScOperator KK SE := g2b_inc (g1ya_fib_isScSubspace S j hD hS hF hδ0 hβ hc0 hc1)

include hδ0 hc1 in
/-- `π_c` maps every level into itself. -/
theorem g2b_proj_isScOperator : IsScOperator (gwIsoLS_proj S j hβ hF hD c) :=
  gwIsoQOS_isScOperator_of_lvl _ fun m v => by
    have h := (g1ya_tor_proj_isScSmooth S j hD hF hδ0 hβ hc1).isSc1.isSc0
    have h1 : (((1 : ℂ), v) : (parDom ℂ SE) m) ∈ (parDom ℂ SE).lvlSet (famDom SE g1ya_half) m := by
      rw [ScBanach.mem_lvlSet, parDom_toBase]
      change 0 < (1 : ℂ).re
      simp
    obtain ⟨y, hy⟩ := h.mem_range m _ h1
    exact ⟨y, by rw [hy, parDom_toBase]⟩

/-- The projection `π_c : H^{3,δ₀}_c → K_c`. -/
def g2b_pK : ScOperator SE KK :=
  g2b_cod (g1ya_fib_isScSubspace S j hD hS hF hδ0 hβ hc0 hc1)
    (g2b_proj_isScOperator S j hD hF hδ0 hβ hc1).toScOperator
    fun x => (gwIsoIC_mem_fib S j hD hF hβ _).2 (by
      rw [IsScOperator.toScOperator_zero]
      exact DFunLike.congr_fun (gwIsoLS_proj_idem S j hβ hF hD hc1) x)

lemma g2b_pK_apply (v : SE 0) :
    (g2b_pK S j hD hS hF hδ0 hβ hc0 hc1 0 v).1 = gwIsoLS_proj S j hβ hF hD c v := by
  refine (g2b_cod_apply _ _ _ v).trans ?_
  rw [IsScOperator.toScOperator_zero]

/-- The inclusion `X_c → X`. -/
def g2b_iX : ScOperator XK XX := g2b_inc (g1za_fib_isScSubspace J S j hS hF hβ hc1)

/-- The projection `Π_c : X → X_c`. -/
def g2b_pX : ScOperator XX XK :=
  g2b_cod (g1za_fib_isScSubspace J S j hS hF hβ hc1) (gwIsoFI_proj J S j hβ hF hS (HFD) c)
    fun x => ⟨x, rfl⟩

lemma g2b_pK_iK (w : (KK) 0) : g2b_pK S j hD hS hF hδ0 hβ hc0 hc1 0
    (g2b_iK S j hD hS hF hδ0 hβ hc0 hc1 0 w) = w :=
  Subtype.ext ((g2b_pK_apply S j hD hS hF hδ0 hβ hc0 hc1 _).trans
    (g2b_K_mem S j hD hS hF hδ0 hβ hc0 hc1 w))

lemma g2b_pX_iX (x : (XK) 0) : g2b_pX J S j hS hF hβ hc1 0
    (g2b_iX J S j hS hF hβ hc1 0 x) = x :=
  Subtype.ext ((g1za_mem_fib J S j hS hF hβ hc1).1 x.2)

/-- **The inclusion of `({Re τ > 0} × K_c) ◁ X_c`** into the ambient strong bundle. -/
def g2b_bI (p : (parDom ℂ KK) 0 × (XK) 0) : (parDom ℂ SE) 0 × (XX) 0 :=
  (g2b_par (g2b_iK S j hD hS hF hδ0 hβ hc0 hc1) 0 p.1, g2b_iX J S j hS hF hβ hc1 0 p.2)

/-- **The projection onto `({Re τ > 0} × K_c) ◁ X_c`.** -/
def g2b_bP (p : (parDom ℂ SE) 0 × (XX) 0) : (parDom ℂ KK) 0 × (XK) 0 :=
  (g2b_par (g2b_pK S j hD hS hF hδ0 hβ hc0 hc1) 0 p.1, g2b_pX J S j hS hF hβ hc1 0 p.2)

/-- **The inclusion is a strong bundle map.** -/
theorem g2b_bI_isStrongBundleMap :
    IsStrongBundleMap (E := parDom ℂ KK) (F := XK) (E' := parDom ℂ SE) (F' := XX)
      (g2b_dom (KK)) (g2b_dom (SE)) (g2b_bI J S j hD hS hF hδ0 hβ hc0 hc1) :=
  g2b_par_isStrongBundleMap _ _

/-- **The projection is a strong bundle map.** -/
theorem g2b_bP_isStrongBundleMap :
    IsStrongBundleMap (E := parDom ℂ SE) (F := XX) (E' := parDom ℂ KK) (F' := XK)
      (g2b_dom (SE)) (g2b_dom (KK)) (g2b_bP J S j hD hS hF hδ0 hβ hc0 hc1) :=
  g2b_par_isStrongBundleMap _ _

/-- **`P ∘ I = 1`.** -/
theorem g2b_bP_bI (p : (parDom ℂ KK) 0 × (XK) 0) : g2b_bP J S j hD hS hF hδ0 hβ hc0 hc1
    (g2b_bI J S j hD hS hF hδ0 hβ hc0 hc1 p) = p :=
  Prod.ext (Prod.ext rfl (g2b_pK_iK S j hD hS hF hδ0 hβ hc0 hc1 _))
    (g2b_pX_iX J S j hS hF hβ hc1 _)

/-- **`I ∘ P` is the strong bundle retraction of the torus chart**, `g1za_RT`. -/
theorem g2b_bI_bP (p : (parDom ℂ SE) 0 × (XX) 0) : g2b_bI J S j hD hS hF hδ0 hβ hc0 hc1
    (g2b_bP J S j hD hS hF hδ0 hβ hc0 hc1 p) = g1za_RT J S j hD hS hF hβ c p :=
  Prod.ext (Prod.ext rfl (g2b_pK_apply S j hD hS hF hδ0 hβ hc0 hc1 _)) rfl

/-- The open set `{Re τ > 0} × K_c` as a retract. -/
theorem g2b_dom_isScRetract : IsScRetract (parDom ℂ KK) univ (g2b_dom (KK)) :=
  (relOpen_of_isOpen g2b_isOpen_dom).isScRetract

/-- The point `(1, 0)`. -/
def g2b_o0 : g2b_dom (KK) := ⟨((1 : ℂ), 0), by change 0 < (1 : ℂ).re; simp⟩

/-- **The open set `{Re τ > 0} × K_c` as an M-polyfold.** -/
abbrev g2b_polyK : MPolyfold (ULift.{1} (g2b_dom (KK))) :=
  saUPolyR (g2b_dom_isScRetract S j hD hS hF hδ0 hβ hc0 hc1) (g2b_o0 S j hD hS hF hδ0 hβ hc0 hc1)

/-- `(τ, w) ↦ (τ, w)`, from the torus chart to `{Re τ > 0} × K_c`. -/
def g2b_toK (q : g1ya_torO S j hD hF hδ0 hβ hc1) : ULift.{1} (g2b_dom (KK)) :=
  ULift.up ⟨g2b_par (g2b_pK S j hD hS hF hδ0 hβ hc0 hc1) 0 q.down.1,
    ((g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).1 q.down.2).1⟩

/-- `(τ, w) ↦ (τ, w)`, from `{Re τ > 0} × K_c` to the torus chart. -/
def g2b_ofK (q : ULift.{1} (g2b_dom (KK))) : g1ya_torO S j hD hF hδ0 hβ hc1 :=
  ULift.up ⟨g2b_par (g2b_iK S j hD hS hF hδ0 hβ hc0 hc1) 0 q.down.1,
    (g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).2
      ⟨q.down.2, g2b_K_mem S j hD hS hF hδ0 hβ hc0 hc1 q.down.1.2⟩⟩

/-- **The torus chart `𝒯` is sc-diffeomorphic to the open set `{Re τ > 0} × K_c` of `ℂ ⊕ K_c`**,
through `(τ, w) ↦ (τ, w)`. -/
theorem g2b_tor_isScDiffeoOn :
    (g1ya_torPoly S j hD hF hδ0 hβ hc1).IsScDiffeoOn (g2b_polyK S j hD hS hF hδ0 hβ hc0 hc1)
      (g2b_toK S j hD hS hF hδ0 hβ hc0 hc1) (g2b_ofK S j hD hS hF hδ0 hβ hc0 hc1) univ univ := by
  refine ⟨?_, ?_, mapsTo_univ _ _, mapsTo_univ _ _, fun q _ => ?_, fun q _ => ?_⟩
  · exact saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
      ((g2b_par (g2b_pK S j hD hS hF hδ0 hβ hc0 hc1)).isScSmooth (isScDomain_univ _))
      (fun _ _ => mem_univ _) fun _ _ => rfl
  · exact saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
      ((g2b_par (g2b_iK S j hD hS hF hδ0 hβ hc0 hc1)).isScSmooth (isScDomain_univ _))
      (fun _ _ => mem_univ _) fun _ _ => rfl
  · exact ULift.ext _ _ (Subtype.ext (Prod.ext rfl
      ((g2b_pK_apply S j hD hS hF hδ0 hβ hc0 hc1 _).trans
        ((g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).1 q.down.2).2)))
  · exact ULift.ext _ _ (Subtype.ext (Prod.ext rfl
      (g2b_pK_iK S j hD hS hF hδ0 hβ hc0 hc1 _)))

end Compare

/-- **The hypotheses can be met.** -/
theorem g2b_witness :
    ∃ (_ : AlmostComplexStructure Euc4 Euc4)
      (A : SectionAtlas (E := Euc4) sphereNode (fun _ => (0 : Euc4))) (_ : gwIso_Sym A)
      (_ : Fin A.nn) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (_ : FormGlueN A)
      (_ : SectionsDense A δ h0 hmono) (_ : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (β : ℝ → ℝ)
      (c : ℂ), 0 < δ 0 ∧ IsCutoff β ∧ c ≠ 0 ∧ ‖c‖ < gwIsoKP_a1 A hF := by
  obtain ⟨J, A, S, j, δ, h0, hmono, F, hD, hS, hF, β, c, -, hδ, hβ, hc0, hc1, -, -⟩ := g1za_witness
  exact ⟨J, A, S, j, δ, h0, hmono, F, hD, hS, hF, β, c, hδ, hβ, hc0, hc1⟩

end GWMemoir
