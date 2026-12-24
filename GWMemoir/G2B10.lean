import GWMemoir.G2B9
import GWMemoir.G2A9
import GWMemoir.G1YE8

/-!
# Propositions 4.7, 4.23, 4.25 over the charts of tori for `E / Λ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.23, 4.25
(pp. 102–121) and Theorem 1.11 (p. 8), for the null-homotopic stable maps of genus `1` into
`Q = E / Λ` with a constant complex structure `J₀`.

The torus chart `{Re τ > 0} × K_c` is an open set of `ℂ ⊕ K_c`, on which
`(τ, w) ↦ D_τ w = ∂̄_τ(⊕_c η_w)` has the chart data and the filling index `2` (`GWMemoir.G2B5`,
`GWMemoir.G2B6`).  Near every point the chart for `E / Λ` with points `(τ, [w])` is
sc-diffeomorphic to it, and the bundle with fibre `X_c` is isomorphic to `({Re τ > 0} × K_c) ◁ X_c`
through `ξ ↦ ν̄⁻¹ ξ`, `ν = τ + \bar τ₀`, which carries the value `g(τ, [w])` of `GWMemoir.G2B9`
to `D_τ w`.

* `g2b_opStmt`: the chart statements with index `2` for `(τ, w) ↦ D_τ w` and every `J₀`.
* `g2b_retr_isScDiffeoOn`, `g2b_torU_isScDiffeoOn`: the torus chart as an open set of `ℂ ⊕ K_c`.
* `g2b_So`, `g2b_Si`: the operators `ξ ↦ ν̄⁻¹ ξ : X → X_c` and `ξ ↦ ν̄ ξ : X_c → X`.
* **`g2bTorV_mk`**: `g(τ, [w]) = ν̄ · D_τ w` for every representative `w`.
* **`g2b_tor_stmt`**: the chart statements with index `2` for the section `(τ, [w]) ↦ g(τ, [w])`
  over any M-polyfold which is an open subset of the chart for `E / Λ`.
* **`g2bTor_stmt`**: the same for the bundle `g2dTor` over the torus chart for a slice `D` at `τ₀`;
  **`g2bTor_slice_stmt`**: over every slice of this uniformizer.
* `g2bTor_witness`, `g2b_skew_witness`: the hypotheses can be met together, with `J₀` skew.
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

/-! ## 1. A retract on `ULift` and an open set of an sc-Banach space -/

section Retr

variable {W : ScBanach} {C O : Set (W 0)} (hO : IsScRetract W C O) (o₀ : O)
  {C' : Set (W 0)} (hU : IsRelOpenInQuadrant W C' O) (u₀ : O)

/-- The two M-polyfold structures of an open set of `W`, on `O` and on `ULift O`. -/
theorem g2b_retr_isScDiffeoOn : (saUPolyR hO o₀).IsScDiffeoOn (LocalBundle.basePolyfold hU u₀)
    ULift.down ULift.up univ univ := by
  have hc : (saUPolyR hO o₀).IsChart (saURetractChart hO o₀) :=
    (saUPolyR hO o₀).isChart_of_mem (mem_singleton _)
  refine ⟨?_, ?_, mapsTo_univ _ _, mapsTo_univ _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact g2b_lbTo hU u₀ (g2d_smooth_chart hc rfl)
  · exact g2d_smooth_of_chart hc rfl (g2b_lbVal hU u₀)

/-- The composition of two sc-diffeomorphisms onto open sets. -/
theorem g2b_comp_univ {X Y Z : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [TopologicalSpace Z] [T2Space Z]
    [ParacompactSpace Z] {P : MPolyfold X} {Q : MPolyfold Y} {R : MPolyfold Z} {f : X → Y}
    {g : Y → X} {f₂ : Y → Z} {g₂ : Z → Y} {U : Set Y} {V : Set Z}
    (h₁ : P.IsScDiffeoOn Q f g univ U) (h₂ : Q.IsScDiffeoOn R f₂ g₂ univ V) :
    P.IsScDiffeoOn R (f₂ ∘ f) (g ∘ g₂) univ (V ∩ g₂ ⁻¹' U) := by
  have h := h₁.comp_inter h₂
  rwa [preimage_univ, univ_inter] at h

end Retr

section Lift

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {d : ℝ} {Ob : Set (StableMap om 1 k d)}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {Ψ : (gwSub Ob hfin).Uniformizer} {Φ : GwIsoFormFam}

/-- The coordinate `ξ` of the point `(q, v)` of the total space is `v`. -/
lemma g2b_lift_x (C : G2dCh Ψ Φ) (q : Ψ.O) (v : C.data.rep.L q) :
    g2dx Φ (C.data.lift q v) = v.1.down := congrArg ULift.down (C.data.ι_lift q v)

end Lift

/-! ## 2. The section `(τ, w) ↦ D_τ w` -/

section Op

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "HC" => gwIsoKP_a1_half hF hc1
local notation "HH" => g1za_H J F hS hF β hc0 (HC)
local notation "SS" => g2d_sop J J₀ F hS hF hβ hc0 (HC)
local notation "KK" => g1ya_K S j hD hS hF hδ0 hβ hc0 hc1
local notation "XK" => g1za_XK J S j h0 hmono hS hF hβ hc1
local notation "RK" => g2b_rdK S j hD hS hF hδ0 hβ hc0 hc1
local notation "RX" => g2b_rdX J S j (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ
local notation "OT" => g1ya_torO S j hD hF hδ0 hβ hc1
local notation "UU" => g2b_dom (KK)
local notation "hU" => relOpen_of_isOpen (g2b_isOpen_dom (Y := KK))
local notation "u0" => g2b_o0 S j hD hS hF hδ0 hβ hc0 hc1
local notation "IX" => g2b_iX J S j (h0 := h0) (hmono := hmono) hS hF hβ hc1
local notation "PX" => g2b_pX J S j (h0 := h0) (hmono := hmono) hS hF hβ hc1

/-- `D_τ` for the constant structure `J₀`. -/
abbrev g2b_Dc (J₀ : E →L[ℝ] E) (τ : ℂ) : ScOperator KK XK := g2b_op (RK) (RX) J₀ τ

local notation "DT" => g2b_Dc J S j F hD hS hF hδ0 hβ hc0 hc1 J₀

include hsq in
/-- **The chart statements with index `2` for `(τ, w) ↦ D_τ w`** over `{Re τ > 0} × K_c`. -/
theorem g2b_opStmt : G2cChartStmt (LocalBundle.bundle (XK) hU u0)
    (LocalBundle.sec (g2b_sec (RK) (RX) J₀)) 2 :=
  ⟨g2b_prop_4_7_section (RK) (RX) J₀ (g2d_sq hsq) _,
    fun x hx => g2b_chartProps (RK) (RX) J₀ (g2d_sq hsq) _ x hx,
    fun x hx => g2b_fillerIndex (RK) (RX) J₀ (g2d_sq hsq) _ x hx⟩

/-- **The torus chart as the open set `{Re τ > 0} × K_c`.** -/
theorem g2b_torU_isScDiffeoOn :
    (g1ya_torPoly S j hD hF hδ0 hβ hc1).IsScDiffeoOn (LocalBundle.basePolyfold hU u0)
      (fun q => (g2b_toK S j hD hS hF hδ0 hβ hc0 hc1 q).down)
      (fun x => g2b_ofK S j hD hS hF hδ0 hβ hc0 hc1 (ULift.up x)) univ univ := by
  have h := (g2b_tor_isScDiffeoOn S j hD hS hF hδ0 hβ hc0 hc1).comp_inter
    (g2b_retr_isScDiffeoOn (g2b_dom_isScRetract S j hD hS hF hδ0 hβ hc0 hc1) u0 hU u0)
  rw [preimage_univ, preimage_univ, univ_inter, univ_inter] at h
  exact h

/-! ## 3. The operators `ν̄⁻¹` and `ν̄` between `X` and `X_c` -/

/-- `ν̄ = conj (b + \bar τ₀)` as a function of `b = τ`. -/
def g2b_nb (τ₀ : G1ybSh) (b : ℂ) : ℂ := conj (b + conj τ₀.1)

lemma g2b_nb_ne (τ₀ : G1ybSh) {b : ℂ} (hb : 0 < b.re) : g2b_nb τ₀ b ≠ 0 := g2b_nu_ne τ₀ ⟨b, hb⟩

lemma g2b_nb_smooth (τ₀ : G1ybSh) : ContDiffOn ℝ ∞ (g2b_nb τ₀) {b : ℂ | 0 < b.re} :=
  (Complex.conjCLE.contDiff.comp (contDiff_id.add contDiff_const)).contDiffOn

lemma g2b_isOpen_re : IsOpen {b : ℂ | 0 < b.re} :=
  isOpen_lt continuous_const Complex.continuous_re

variable (J₀) in
/-- `ξ ↦ ν̄⁻¹ ξ`, from `X` to `X_c`. -/
def g2b_So (τ₀ : G1ybSh) (b : ℂ) : ScOperator XX XK := (PX).comp (SS 1 (g2b_nb τ₀ b)⁻¹)

variable (J₀) in
/-- `ξ ↦ ν̄ ξ`, from `X_c` to `X`. -/
def g2b_Si (τ₀ : G1ybSh) (b : ℂ) : ScOperator XK XX := (SS 1 (g2b_nb τ₀ b)).comp (IX)

local notation "So" => g2b_So J J₀ S j (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1
local notation "Si" => g2b_Si J J₀ S j (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1

include hc0 in
lemma g2b_iX_pX {y : (XX) 0} (hy : G1zaCore J F hS hF β c y) : IX 0 (PX 0 y) = y :=
  (g1za_core_iff J S j F hS hF hβ hc0 hc1 y).2 hy

lemma g2b_iX_So (τ₀ : G1ybSh) (b : ℂ) (y : (XX) 0) :
    IX 0 (So τ₀ b 0 y) = SS 1 (g2b_nb τ₀ b)⁻¹ 0 y :=
  g2b_iX_pX J S j F hS hF hβ hc0 hc1 (g2d_sop_core J J₀ F hS hF hβ hc0 (HC) _ _ y)

include hsq in
lemma g2b_Si_So (τ₀ : G1ybSh) {b : ℂ} (hb : 0 < b.re) {y : (XX) 0}
    (hy : G1zaCore J F hS hF β c y) : Si τ₀ b 0 (So τ₀ b 0 y) = y := by
  change SS 1 _ 0 (IX 0 (So τ₀ b 0 y)) = y
  rw [g2b_iX_So, g2d_sop_mul J F hS hF hβ hc0 (HC) hsq, one_mul,
    mul_inv_cancel₀ (g2b_nb_ne τ₀ hb)]
  exact g2d_sop_one J F hS hF hβ hc0 (HC) hy

include hsq in
lemma g2b_So_Si (τ₀ : G1ybSh) {b : ℂ} (hb : 0 < b.re) (x : (XK) 0) :
    So τ₀ b 0 (Si τ₀ b 0 x) = x := by
  change PX 0 (SS 1 _ 0 (SS 1 _ 0 (IX 0 x))) = x
  rw [g2d_sop_mul J F hS hF hβ hc0 (HC) hsq, one_mul, inv_mul_cancel₀ (g2b_nb_ne τ₀ hb)]
  exact (congrArg (PX 0) (g2d_sop_one J F hS hF hβ hc0 (HC)
    (g2b_X_mem J S j F hS hF hβ hc0 hc1 x))).trans (g2b_pX_iX J S j hS hF hβ hc1 x)

theorem g2b_So_smooth (τ₀ : G1ybSh) :
    IsScSmooth (E := (ScBanach.const ℂ).prod XX) (F := XK) (famDom XX {b : ℂ | 0 < b.re})
      fun p => So τ₀ p.1 0 p.2 := by
  have h := g2d_sop_fam J (J₀ := J₀) F hS hF hβ hc0 (HC) 1 g2b_isOpen_re
    ((g2b_nb_smooth τ₀).inv fun b hb => g2b_nb_ne τ₀ hb) (T := fun _ => ScOperator.id XX)
    (g1za_smooth_of_fam g2b_isOpen_re fun n => isScFam_const n _ _)
  exact IsScSmooth.comp (isScDomain_famDom g2b_isOpen_re) (isScDomain_univ _)
    ((PX).isScSmooth (isScDomain_univ _)) h (mapsTo_univ _ _)

theorem g2b_Si_smooth (τ₀ : G1ybSh) :
    IsScSmooth (E := (ScBanach.const ℂ).prod XK) (F := XX) (famDom XK {b : ℂ | 0 < b.re})
      fun p => Si τ₀ p.1 0 p.2 :=
  g2d_sop_fam J (J₀ := J₀) F hS hF hβ hc0 (HC) 1 g2b_isOpen_re (g2b_nb_smooth τ₀)
    (T := fun _ => IX) (g1za_smooth_of_fam g2b_isOpen_re fun n => isScFam_const n _ _)

/-! ## 4. The value for a representative -/

variable (L : TorusLattice E)

local notation "PP" => g1ydTP L S j hD hF hδ0 hβ hc1
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1
local notation "VT" => g2bTorV J J₀ F hS hF hβ hc0 hc1 (δ := δ) (h0 := h0) (hmono := hmono) (TF)

include hS in
/-- `∂̄_τ` of the lift is the same for all representatives. -/
theorem g2b_dbar_rep (J₀ : E →L[ℝ] E) (τ : ℂ) (q : OT) :
    g2b_dbar τ J₀ ((TF).F (PP q)) =
      g2b_dbar τ J₀ (g1ye_fO S j hD hF hδ0 hβ hc0 hc1 q) := by
  obtain ⟨-, l, -, h⟩ := (g1ye_P_eq_iff L S j hD hF hδ0 hβ hc1 _ _).1
    (g1ye_P_rep L S j hD hF hδ0 hβ hc1 (PP q))
  have h1 := (g1ye_G_add_iff S j hD hS hF hδ0 hβ hc0 hc1 (g1ye_mem_K S j hD hF hδ0 hβ hc1 _)
    (g1ye_mem_K S j hD hF hδ0 hβ hc1 _) l).2 h
  have e : g1ye_fO S j hD hF hδ0 hβ hc0 hc1 q = (TF).F (PP q) + fun _ => l := funext h1
  have hl : G2bC1 fun _ : G1yaT => l := by
    unfold G2bC1
    exact contDiff_const
  have h2 := g2b_dbar_add τ J₀ (g2b_lift_contDiff_one le_rfl ((TF).F_mem (PP q))) hl
  rw [g2b_dbar_const, add_zero] at h2
  exact ((congrArg (g2b_dbar τ J₀) e).trans h2).symm

/-- The reading of `D_τ w` for a point `(τ, w)` of the torus chart. -/
theorem g2b_Dc_toK (q : OT) (t : G1yaT) :
    HH (IX 0 (DT q.down.1.1 0 (g2b_toK S j hD hS hF hδ0 hβ hc0 hc1 q).down.1.2)) t =
      g2b_dbar q.down.1.1 J₀ (g1ye_fO S j hD hF hδ0 hβ hc0 hc1 q) t := by
  have h := g2b_op_rd (RK) (RX) J₀ q.down.1.1 0 (g2b_toK S j hD hS hF hδ0 hβ hc0 hc1 q).down.1.2
  have e : g2b_GK S j hD hS hF hδ0 hβ hc0 hc1 (g2b_toK S j hD hS hF hδ0 hβ hc0 hc1 q).down.1.2 =
      g1ye_fO S j hD hF hδ0 hβ hc0 hc1 q :=
    congrArg (g1ya_G hD β hc0 (HC)) ((g2b_pK_apply S j hD hS hF hδ0 hβ hc0 hc1 q.down.1.2).trans
      (g1ye_mem_K S j hD hF hδ0 hβ hc1 q))
  exact (congrFun h t).trans (congrArg (fun f => g2b_dbar q.down.1.1 J₀ f t) e)

/-- **`g(τ, [w]) = ν̄ · D_τ w`** for every representative `w ∈ K_c`. -/
theorem g2bTorV_mk (τ₀ : G1ybSh) (q : OT) : VT τ₀ (PP q) =
    Si τ₀ q.down.1.1 0 (DT q.down.1.1 0 (g2b_toK S j hD hS hF hδ0 hβ hc0 hc1 q).down.1.2) := by
  refine (g2bVec_unique J F hS hF hβ hc0 (HC) τ₀ _ ((TF).F_mem (PP q))
    (g2d_sop_core J J₀ F hS hF hβ hc0 (HC) _ _ _) fun t => ?_).symm
  have hs : (TF).sh (PP q) = g1ye_shO S j hD hF hδ0 hβ hc1 q :=
    g1ye_sh_mk L S j hD hF hδ0 hβ hc1 q
  refine (g2d_sop_H J J₀ F hS hF hβ hc0 (HC) _ _ _ t).trans ?_
  rw [inv_one, g1yb_sl_one, hs]
  refine congrArg (g2d_mul J₀ (g2b_nb τ₀ q.down.1.1)) ?_
  refine (g2b_Dc_toK J S j F hD hS hF hδ0 hβ hc0 hc1 q t).trans ?_
  exact (congrFun (g2b_dbar_rep S j hD hS hF hδ0 hβ hc0 hc1 L J₀ q.down.1.1 q) t).symm

/-! ## 5. The chart statements -/

section Stmt

include hsq in
/-- **The chart statements with index `2` for `(τ, [w]) ↦ ((τ, [w]), g(τ, [w]))`** over every
M-polyfold which is an open subset of the chart for `E / Λ`. -/
theorem g2b_tor_stmt {O : Type 1} [TopologicalSpace O] [T2Space O] [ParacompactSpace O]
    {PO : MPolyfold O} {a : O → ULift.{1} (gwIsoFB_D (FAM))} [ParacompactSpace (g2dK (FAM) a)]
    (ha : PO.IsScSmoothMap (gwIsoFB_PD (FAM)) a) (hac : ∀ o, (a o).down.1 = c)
    {r : O → G1ydTO L S j hD hF hδ0 hβ hc1} {r' : G1ydTO L S j hD hF hδ0 hβ hc1 → O}
    {V : Set (G1ydTO L S j hD hF hδ0 hβ hc1)}
    (hr : PO.IsScDiffeoOn (g1ydTPoly L S j hD hF hδ0 hβ hc1) r r' univ V)
    (τ₀ : G1ybSh) {f : O → g2dK (FAM) a} (hf : IsSection (g2dp (FAM) a) f)
    (hfv : ∀ o, g2dx (FAM) (f o) = VT τ₀ (r o)) : G2cChartStmt (g2dB (FAM) ha) f 2 := by
  refine g2b_stmt_of_local (g2b_opStmt J hsq S j F hD hS hF hδ0 hβ hc0 hc1) hf fun o => ?_
  obtain ⟨q, hq⟩ := g1ydTP_surjective L S j hD hF hδ0 hβ hc1 (r o)
  obtain ⟨U₁, U₂, s, hqU, hd⟩ := g1ydTP_isLocalScDiffeo L S j hD hF hδ0 hβ hc1 q
  have h1 := (hr.comp_inter hd.symm).comp_inter (g2b_torU_isScDiffeoOn S j hD hS hF hδ0 hβ hc0 hc1)
  have hmem : ∀ y ∈ (univ ∩ r ⁻¹' U₂) ∩ (s ∘ r) ⁻¹' univ, PP (s (r y)) = r y := fun y hy =>
    hd.right_inv _ hy.1.2
  have hb := g2d_smooth_op (MPolyfold.IsScSmoothOn.comp (g2b_lbVal hU u0) h1.isScSmoothOn
    (mapsTo_univ _ _)) ((ScBanach.const ℂ).prodFstOp (KK))
  obtain ⟨M, hM1, hM2⟩ := g2b_locIso ha hU u0 h1 hb g2b_isOpen_re
    (fun y _ => (g1ye_shO S j hD hF hδ0 hβ hc1 (s (r y))).2)
    (g2b_So_smooth J S j F hS hF hβ hc0 hc1 (J₀ := J₀) τ₀)
    (g2b_Si_smooth J S j F hS hF hβ hc0 hc1 (J₀ := J₀) τ₀)
    (fun y _ ξ hξ => g2b_Si_So J hsq S j F hS hF hβ hc0 hc1 τ₀
      (g1ye_shO S j hD hF hδ0 hβ hc1 (s (r y))).2
      ((g2d_mem_L J S j F hS hF hβ hc0 hc1 ξ).1 (by rwa [hac] at hξ)))
    (fun y _ x => ⟨by
      rw [hac]
      exact (g2d_mem_L J S j F hS hF hβ hc0 hc1 _).2 (g2d_sop_core J J₀ F hS hF hβ hc0 (HC) _ _ _),
      g2b_So_Si J hsq S j F hS hF hβ hc0 hc1 τ₀ (g1ye_shO S j hD hF hδ0 hβ hc1 (s (r y))).2 x⟩)
  refine ⟨_, _, M, ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩, fun y hy => ?_⟩
  · change r o ∈ U₂
    rw [← hq]
    exact hd.mapsTo hqU
  · rw [hM1, hM2]
    have hp : g2dp (FAM) a (f y) = y := hf y
    have e := g2bTorV_mk J S j F hD hS hF hδ0 hβ hc0 hc1 (J₀ := J₀) L τ₀ (s (r y))
    rw [hmem y hy] at e
    refine Prod.ext (congrArg
      (fun y => (g2b_toK S j hD hS hF hδ0 hβ hc0 hc1 (s (r y))).down) hp) ?_
    change So τ₀ (s (r (g2dp (FAM) a (f y)))).down.1.1 0 (g2dx (FAM) (f y)) = _
    rw [hp, hfv, e]
    exact g2b_So_Si J hsq S j F hS hF hβ hc0 hc1 τ₀ (g1ye_shO S j hD hF hδ0 hβ hc1 (s (r y))).2 _

end Stmt

/-! ## 6. The bundle over the torus charts and over their slices -/

section Unif

variable (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))

include hδ0 in
/-- **Propositions 4.7, 4.23, 4.25 and the index `2` over the torus chart for a slice `D` at `τ₀`**:
the section `(τ, [w]) ↦ g(τ, [w])` of the bundle `g2dTor` is sc-smooth and regularizing, and at
every smooth point it has the chart data and the filling index `2`. -/
theorem g2bTor_stmt {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
    (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)) {τ₀ : G1ybSh} {D : Set G1ybSh}
    (hsl : G1ybIsSlice τ₀ D) (hOb : ∀ z, (TF).sh z ∈ D → (TF).Psi hsq hskew (δ 0) z ∈ Ob)
    [Nonempty ((TF).OD D)] :
    G2cChartStmt
      (g2dTor J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl hOb (h0 := h0)
        (hmono := hmono)).data.B
      (fun z => (g2dTor J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl hOb (h0 := h0)
        (hmono := hmono)).data.lift z
          (g2bTor J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl hOb z)) 2 := by
  set R := g2dTor J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl hOb (h0 := h0) (hmono := hmono)
  exact g2b_tor_stmt J hsq S j F hD hS hF hδ0 hβ hc0 hc1 L R.a_smooth (fun _ => rfl)
    (MPolyfold.isScDiffeoOn_subtypeVal (P := (TF).P) ((TF).isOpen_OD hsl)) τ₀
    (fun z => R.data.p_lift z (g2bTor J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl hOb z))
    fun z => g2b_lift_x R z (g2bTor J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl hOb z)

include hδ0 in
/-- **The same over every slice of this uniformizer.** -/
theorem g2bTor_slice_stmt {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
    (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)) {τ₀ : G1ybSh} {D : Set G1ybSh}
    (hsl : G1ybIsSlice τ₀ D) (hOb : ∀ z, (TF).sh z ∈ D → (TF).Psi hsq hskew (δ 0) z ∈ Ob)
    [Nonempty ((TF).OD D)] (s : G1ycSl ((TF).unif hsq hskew (δ 0) hsl hfin hOb)) :
    G2cChartStmt
      ((g2dTor J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl hOb (h0 := h0)
        (hmono := hmono)).slice s).data.B
      (fun v => ((g2dTor J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl hOb (h0 := h0)
        (hmono := hmono)).slice s).data.lift v
          (g2bTor J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl hOb (show s.V from v).1)) 2 := by
  set R := (g2dTor J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl hOb (h0 := h0)
    (hmono := hmono)).slice s
  have h1 := g2b_comp_univ (MPolyfold.isScDiffeoOn_subtypeVal
    (P := ((TF).unif hsq hskew (δ 0) hsl hfin hOb).P) s.isOpen)
      (MPolyfold.isScDiffeoOn_subtypeVal (P := (TF).P) ((TF).isOpen_OD hsl))
  exact g2b_tor_stmt J hsq S j F hD hS hF hδ0 hβ hc0 hc1 L R.a_smooth (fun _ => rfl) h1 τ₀
    (fun z => R.data.p_lift z
      (g2bTor J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl hOb (show s.V from z).1))
    fun z => g2b_lift_x R z
      (g2bTor J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl hOb (show s.V from z).1)

end Unif

end Op

/-! ## 7. A witness -/

/-- **The hypotheses can be met together**: for every lattice `Λ` and every `J₀` with `J₀² = -1`
which is skew there are the constant structure `J = J₀`, an atlas along `u ≡ 0` with its symmetry,
stereographic neck charts and far discs, weights `0 < δ₀ < δ₁ < … < 2π`, the density of the
sections, both kinds of gluing data, a cut-off function, a reference value `c`, a slice `D` with
objects over it, and a set of stable maps containing them with finite sets of isomorphisms. -/
theorem g2bTor_witness {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
    (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) (τ₀ : G1ybSh) :
    ∃ (J : AlmostComplexStructure E E) (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E)))
      (S : gwIso_Sym A) (j : Fin A.nn) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
      (_ : FormGlueN A) (_ : GlueDataN A) (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A)
      (hF : gwIsoKI_Far A) (hδ0 : 0 < δ 0) (β : ℝ → ℝ) (hβ : IsCutoff β) (c : ℂ) (hc0 : c ≠ 0)
      (hc1 : ‖c‖ < gwIsoKP_a1 A hF) (D : Set G1ybSh)
      (Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))),
      (∀ m, δ m < 2 * Real.pi) ∧ (∀ x, J.J x = J₀) ∧ G1ybIsSlice τ₀ D ∧
        Nonempty ((g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1).OD D) ∧
        (∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)) ∧
        ∀ z, (g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1).sh z ∈ D →
          (g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1).Psi hsq hskew (δ 0) z ∈ Ob := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  obtain ⟨G⟩ := g1xb_nonempty_glue ((g1xbStd_iff A).2 hS) ((g1xbFar_iff A).2 hF)
  obtain ⟨F⟩ := gwIsoKD_nonempty_glue (gwIsoKD_charts_of_std hF hS) S2_target
  have hD := gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS
  have hδ0 := nodeWeights_spec.1
  have hδ := nodeWeights_spec.2.2 0
  have hc0 := g1ya_ast_ne hF
  have hc1 := g1ya_ast_lt hF
  obtain ⟨D, hsl, -, -⟩ := g1yb_exists_slice τ₀ (W := univ) univ_mem
  exact ⟨g2aCst J₀ hsq, A, S, j, nodeWeights, hδ0.le, nodeWeights_spec.2.1, F, G, hD, hS, hF, hδ0,
    _, isCutoff_stdCutoff, _, hc0, hc1, D,
    g1yeOb L hsq hskew S j hD hS hF hδ0 hδ isCutoff_stdCutoff hc0 hc1, nodeWeights_spec.2.2,
    fun _ => rfl, hsl,
    g1ye_torFam_nonempty L S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1 ⟨τ₀, hsl.mem⟩,
    g1yeOb_finite L hsq hskew S j hD hS hF hδ0 hδ isCutoff_stdCutoff hc0 hc1,
    fun z _ => .inr ⟨z, rfl⟩⟩

/-- **A lattice in `ℂⁿ` and a skew `J₀` with `J₀² = -1`**: `ℤ²ⁿ` and the standard structure. -/
theorem g2b_skew_witness (n : ℕ) : ∃ (_ : TorusLattice (StdE n)) (J₀ : StdE n →L[ℝ] StdE n),
    J₀.comp J₀ = -ContinuousLinearMap.id ℝ (StdE n) ∧
      ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w) :=
  ⟨stdLattice n, stdJ n, stdJ_sq n, stdJ_skew n⟩

end GWMemoir
