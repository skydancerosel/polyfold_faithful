import GWMemoir.G2F4
import GWMemoir.G2D11
import GWMemoir.G2E2

/-!
# Readings of the charts of `Z` in `{Re τ > 0} × K_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8) and
Theorem 4.6 (p. 101), for the null-homotopic stable maps of genus `1` into `E / Λ`; 2021 book,
Definitions 6.6.16, 12.5.4.

The standard torus chart is the bundle `({Re τ > 0} × K_c) ◁ X_c` with the section
`(τ, w) ↦ D_τ w`.  A reading of a bundle over a chart `Ψ` of stable maps is a local isomorphism `M`
to it such that `Ψ(q)` is isomorphic to `(T_τ, 0, π_Λ ∘ ⊕_c η_w)`, `(τ, w) = M(q)`, and the vector
`ξ` over `q` is the pull-back of the form with value `M(ξ)` on `∂_s`.

* `g2fMap`, `G2fRd`.
* **`G2fRd.sec`**: a reading carries the Cauchy–Riemann section to `(τ, w) ↦ D_τ w`.
* **`G2fRd.tr`**, **`G2fRd.JF`**: two readings differ by `(τ', w') = (M τ, w ∘ M⁻¹ + λ)`, complex
  linear on the fibres.
* **`g2f_rd_exists`**: a chart with a covered sc-diffeomorphism to the family of the tori
  (`GWMemoir.G2dCov`) has a reading near the point; `g2fTor_cov`: the torus charts have it.
* `g2f_std_tame`, `g2f_std_bump`: `{Re τ > 0} × K_c` is tame and admits bump functions.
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

/-! ## 0. Isomorphisms of maps from tori, with forms -/

/-- **An isomorphism `(T_τ, 0, π_Λ ∘ f) → (T_τ', 0, π_Λ ∘ f')`** is given by `B ∈ SL₂(ℤ)` and
`l ∈ Λ`; forms with values `h`, `h'` on `∂_s` which correspond satisfy `h = u · h' ∘ B`. -/
theorem g2f_classify {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : TorusLattice E} {J₀ : E →L[ℝ] E}
    {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
    {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)} {d : ℝ} {τ τ' : G1ybSh}
    {f f' : G1yaT → E} {hf : f ∈ g1ya_Hk E 3} {hf' : f' ∈ g1ya_Hk E 3}
    (g : StableMap.Iso (g1ye_map L hsq hskew d τ f hf) (g1ye_map L hsq hskew d τ' f' hf')) :
    ∃ (B : SL2) (l : E), l ∈ L.Λ ∧ B • τ = τ' ∧ (∀ t, f' (g1yb_sl B t) = f t + l) ∧
      ∃ u : ℂ, u ≠ 0 ∧ ∀ h h' : G1yaT → E,
        G2dRel (⟨_, _, g⟩ : GWMor (torusOmega L J₀ hsq hskew) 1 3 d) (g2dTs J₀ τ 1 h)
          (g2dTs J₀ τ' 1 h') → ∀ t, g2d_mul J₀ u (h' (g1yb_sl B t)) = h t := by
  obtain ⟨B, hB, hm, rfl⟩ := g1ye_iso_classify g
  obtain ⟨l, hl, hl'⟩ := (g1ye_mod_iff (L := L) hf hf' B).1 hm
  refine ⟨B, l, hl, hB, hl', conj (g1yb_c B τ), (map_ne_zero (starRingEnd ℂ)).2
    (inv_ne_zero (g1yb_den_ne B _)), fun h h' h5 t => ?_⟩
  obtain ⟨θ, θ', e1, e2, e3⟩ := h5
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 e1).2
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 e2).2
  have h6 := (g2d_pull_ofVal hsq B hB _).symm.trans e3
  have h7 := congrFun (g2d_ofVal_injective (J₀ := J₀) (g1yb_surf τ) h6) t
  rwa [inv_one, g2d_mul_one, g2d_mul_one] at h7

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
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
local notation "GK" => g2b_GK S j hD hS hF hδ0 hβ hc0 hc1
local notation "HX" => g2b_HX J S j (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ
local notation "UU" => g2b_dom (KK)
local notation "hU" => relOpen_of_isOpen (g2b_isOpen_dom (Y := KK))
local notation "u0" => g2b_o0 S j hD hS hF hδ0 hβ hc0 hc1
local notation "IX" => g2b_iX J S j (h0 := h0) (hmono := hmono) hS hF hβ hc1
local notation "PX" => g2b_pX J S j (h0 := h0) (hmono := hmono) hS hF hβ hc1
local notation "BB" => LocalBundle.bundle (XK) hU u0
local notation "SEC" => LocalBundle.sec (U := UU) (g2b_sec (RK) (RX) J₀)
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1

/-! ## 1. The base -/

/-- **`{Re τ > 0} × K_c` has `d = 0` and dominated norms.** -/
theorem g2f_std_good : P1ChartGood (LocalBundle.basePolyfold hU u0) := by
  have hd := g2b_torU_isScDiffeoOn S j hD hS hF hδ0 hβ hc0 hc1
  exact g2e_chartGood_of_cover (fun _ => ⟨univ, univ, _, mem_univ _, hd⟩)
    (fun y => ⟨_, hd.right_inv y (mem_univ _)⟩)
    (p1_chartGood_retract (g1ya_tor_isScRetract S j hD hF hδ0 hβ hc1) univ_prod_univ (g2e_quad hD)
      (g1ya_tor_o0 S j hD hF hδ0 hβ hc1))

theorem g2f_std_tame : (LocalBundle.basePolyfold hU u0).IsTame :=
  MPolyfold.isTame_of_degIndex_eq_zero _ fun x =>
    (g2f_std_good S j hD hS hF hδ0 hβ hc0 hc1 x).1

theorem g2f_std_bump : (LocalBundle.basePolyfold hU u0).AdmitsBumpFunctions :=
  MPolyfold.admitsBumpFunctions_of_quadDominated fun x =>
    (g2f_std_good S j hD hS hF hδ0 hβ hc0 hc1 x).2

/-! ## 2. Readings -/

lemma g2f_GK_mem (w : (KK) 0) : GK w ∈ g1ya_Hk E 3 := by
  have h := (RK).lvl 0 w
  rwa [(KK).toBase_zero] at h

/-- **The stable map `(T_τ, 0, π_Λ ∘ ⊕_c η_w)`** of a point `(τ, w)`. -/
def g2fMap (x : UU) : StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0) :=
  g1ye_map L hsq hskew (δ 0) (g2fsh x) (GK x.1.2) (g2f_GK_mem S j hD hS hF hδ0 hβ hc0 hc1 x.1.2)

local notation "MP" => g2fMap L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1

variable {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {Ψ : (gwSub Ob hfin).Uniformizer} (C : G2dCh Ψ (gwIsoFT_fam J S j δ h0 hmono hS hF hβ))

/-- **A reading of the bundle of a chart in the standard torus chart**: over an isomorphism from
`Ψ(q)` to the stable map of `(τ, w) = M(q)`, the form of `ξ` is the pull-back of the form with value
`M(ξ)` on `∂_s`. -/
structure G2fRd {U : Set Ψ.O} {U' : Set UU} (M : LocalIso C.data.B (BB) U U') : Prop where
  rel : ∀ q ∈ U, ∃ φ : GWMor (torusOmega L J₀ hsq hskew) 1 3 (δ 0), φ.1 = (Ψ.obj q).1 ∧
    φ.2.1 = MP (M.ϕ q) ∧ ∀ k : C.data.K, C.data.p k = q →
      G2dRel φ (C.sg q (g2dx (FAM) k)) (g2dTs J₀ (g2fsh (M.ϕ q)) 1 (HX (M.Φ k).2))

variable {L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1 C}

local notation "RD" => G2fRd L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1

variable (L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1) in
/-- The form `∂̄_{J₀}` of the stable map of `(τ, w)` is the one of `D_τ w`. -/
theorem g2f_form (x : UU) :
    g2dTs J₀ (g2fsh x) 1 (HX (g2b_sec (RK) (RX) J₀ x.1)) = g2dForm (torusJ L J₀ hsq) (MP x) := by
  refine Eq.trans ?_ (g2dForm_of_nodes (torusJ L J₀ hsq) (α := MP x) rfl).symm
  refine Eq.trans ?_ (g2bVec_sg (h0 := h0) (hmono := hmono) J hsq hskew F hS hF hβ hc0 (HC) L (δ 0)
    (g2fsh x) (g2fsh x) (g2f_GK_mem S j hD hS hF hδ0 hβ hc0 hc1 x.1.2))
  refine congrArg (fun w => (⟨g1yb_surf (g2fsh x), g2d_ofVal J₀ (g1yb_surf (g2fsh x)) w⟩ :
    G2dSig E)) (funext fun t => ?_)
  refine Eq.trans ?_ (congrArg (g2d_mul J₀ _) (g2bVec_H (h0 := h0) (hmono := hmono) J F hS hF hβ hc0
    (HC) (g2fsh x) (g2fsh x) (g2f_GK_mem S j hD hS hF hδ0 hβ hc0 hc1 x.1.2) t)).symm
  rw [g2d_mul_inv hsq (g2b_nu_ne _ _), inv_one, g2d_mul_one]
  have h := g2b_op_rd (RK) (RX) J₀ x.1.1 0 x.1.2
  rw [(XK).toBase_zero, (KK).toBase_zero] at h
  exact congrFun h t

namespace G2fRd

/-- **A reading carries the Cauchy–Riemann section to `(τ, w) ↦ D_τ w`.** -/
theorem sec {U : Set Ψ.O} {U' : Set UU} {R₁ : LocalIso C.data.B (BB) U U'}
    (hM : (RD) C R₁) {g : ∀ q, C.data.rep.L q} (hg : G2dCR C (torusJ L J₀ hsq) g) :
    EqOn (fun q => C.data.lift q (g q)) (R₁.Ψ ∘ SEC ∘ R₁.ϕ) U := by
  refine g2b_eqOn_of_comm R₁ (fun q => C.data.p_lift q (g q)) fun q hq => ?_
  obtain ⟨φ, h1, h2, h3⟩ := hM.rel q hq
  have h4 := h3 (C.data.lift q (g q)) (C.data.p_lift q (g q))
  rw [g2b_lift_x, hg.val] at h4
  have h5 := h4.unique (g2dForm_rel (torusJ L J₀ hsq) φ h1 h2)
  rw [← g2f_form L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1] at h5
  have h6 := (RX).inj (g2dTs_inj hsq one_ne_zero h5)
  refine Prod.ext ?_ h6
  exact (R₁.covers _ (by rw [C.data.p_lift]; exact hq)).trans
    (congrArg R₁.ϕ (C.data.p_lift q (g q)))

/-- **Two readings differ by an isomorphism of tori.** -/
theorem tr {U : Set Ψ.O} {U' : Set UU} {R₁ : LocalIso C.data.B (BB) U U'}
    (hM : (RD) C R₁) {V : Set Ψ.O} {V' : Set UU} {R₂ : LocalIso C.data.B (BB) V V'}
    (hN : (RD) C R₂) {q : Ψ.O} (hq : q ∈ U) (hq' : q ∈ V) :
    ∃ (B : SL2) (l : E), l ∈ L.Λ ∧ G2fTr (GK) B l (R₁.ϕ q) (R₂.ϕ q) ∧ ∃ u : ℂ, u ≠ 0 ∧
      ∀ k : C.data.K, C.data.p k = q → ∀ t,
        g2d_mul J₀ u (HX (R₂.Φ k).2 (g1yb_sl B t)) = HX (R₁.Φ k).2 t := by
  obtain ⟨⟨α, β', f⟩, h1, h2, h3⟩ := hM.rel q hq
  obtain ⟨⟨α', β'', f'⟩, h1', h2', h3'⟩ := hN.rel q hq'
  change α = _ at h1
  change α' = _ at h1'
  change β' = _ at h2
  change β'' = _ at h2'
  subst h1 h1' h2 h2'
  have h4 : ∀ k : C.data.K, C.data.p k = q →
      G2dRel (⟨_, _, f.symm.trans f'⟩ : GWMor (torusOmega L J₀ hsq hskew) 1 3 (δ 0))
        (g2dTs J₀ (g2fsh (R₁.ϕ q)) 1 (HX (R₁.Φ k).2))
        (g2dTs J₀ (g2fsh (R₂.ϕ q)) 1 (HX (R₂.Φ k).2)) :=
    fun k hk => by
      have h := (h3 k hk).symm.comp (m := ⟨_, _, f'⟩) rfl (h3' k hk)
      rwa [GWMor.comp_mk] at h
  obtain ⟨B, l, hl, hB, hl', u, hu, h⟩ := g2f_classify (f.symm.trans f')
  exact ⟨B, l, hl, ⟨((g1yb_act_val B _).symm.trans (congrArg G1ybSh.val hB)).symm, hl'⟩, u, hu,
    fun k hk => h _ _ (h4 k hk)⟩

/-- **The complex structures of the fibres correspond** under two readings. -/
theorem JF {U : Set Ψ.O} {U' : Set UU} {R₁ : LocalIso C.data.B (BB) U U'}
    (hM : (RD) C R₁) {V : Set Ψ.O} {V' : Set UU} {R₂ : LocalIso C.data.B (BB) V V'}
    (hN : (RD) C R₂) {q : Ψ.O} (hq : q ∈ U) (hq' : q ∈ V) {k k' : C.data.K}
    (hk : C.data.p k = q) (hk' : C.data.p k' = q)
    (h : (R₁.Φ k').2 = g2fPost (RX) J₀ 0 (R₁.Φ k).2) :
    (R₂.Φ k').2 = g2fPost (RX) J₀ 0 (R₂.Φ k).2 := by
  obtain ⟨B, l, -, -, u, hu, h1⟩ := hM.tr hN hq hq'
  refine (RX).inj (funext fun t => ?_)
  obtain ⟨t, rfl⟩ : ∃ s, g1yb_sl B s = t := ⟨_, g2f_sl_inv B t⟩
  have h2 := h1 k' hk' t
  rw [h, g2fPost_rd, ← h1 k hk t] at h2
  rw [g2fPost_rd]
  have h3 : ∀ e, J₀ (g2d_mul J₀ u e) = g2d_mul J₀ u (J₀ e) := fun e => by
    simp only [g2d_mul_apply, map_add, map_smul]
  rw [h3] at h2
  have h4 := congrArg (g2d_mul J₀ u⁻¹) h2
  rwa [g2d_mul_inv hsq hu, g2d_mul_inv hsq hu] at h4

end G2fRd

/-! ## 3. The existence of readings -/

include hδ0 in
/-- **A chart with a covered sc-diffeomorphism to the family of the tori near `q₀` has a reading
near `q₀`.** -/
theorem g2f_rd_exists {q₀ : Ψ.O}
    (K : G2dCov J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin C q₀) :
    ∃ (U : Set Ψ.O) (U' : Set UU) (R₁ : LocalIso C.data.B (BB) U U'), q₀ ∈ U ∧ (RD) C R₁ := by
  obtain ⟨q, hq⟩ := g1ydTP_surjective L S j hD hF hδ0 hβ hc1 (K.f q₀)
  obtain ⟨U₁, U₂, s, hqU, hd⟩ := g1ydTP_isLocalScDiffeo L S j hD hF hδ0 hβ hc1 q
  have h1 := (K.diffeo.comp_inter hd.symm).comp_inter
    (g2b_torU_isScDiffeoOn S j hD hS hF hδ0 hβ hc0 hc1)
  have hU' : ∀ y ∈ (K.U ∩ K.f ⁻¹' U₂) ∩ (s ∘ K.f) ⁻¹' univ, y ∈ K.U := fun y hy => hy.1.1
  have hmem : ∀ y ∈ (K.U ∩ K.f ⁻¹' U₂) ∩ (s ∘ K.f) ⁻¹' univ,
      g1ydTP L S j hD hF hδ0 hβ hc1 (s (K.f y)) = K.f y := fun y hy => hd.right_inv _ hy.1.2
  have hR : ∀ y ∈ K.U, ∀ ξ ∈ gwIsoFB_L (FAM) (C.a y).down.1,
      IX 0 (PX 0 (K.R (K.b y) 0 ξ)) = K.R (K.b y) 0 ξ := fun y hy ξ hξ =>
    g2b_iX_pX J S j F hS hF hβ hc0 hc1 (K.R_core y hy ξ hξ).1
  obtain ⟨R₁, hM1, hM2⟩ := g2b_locIso C.a_smooth hU u0 h1
    (K.b_smooth.mono h1.isScSmoothOn.isOpen hU') K.isOpen (fun y hy => K.mapsTo (hU' y hy))
    (S := fun b => (PX).comp (K.R b)) (S' := fun b => (K.R' b).comp (IX))
    (g2d_fam_comp K.isOpen (T := fun _ => PX)
      (g1za_smooth_of_fam K.isOpen fun n => isScFam_const n _ _) K.R_smooth)
    (g2d_fam_comp K.isOpen (S := fun _ => IX) K.R'_smooth
      (g1za_smooth_of_fam K.isOpen fun n => isScFam_const n _ _))
    (fun y hy ξ hξ => (congrArg (K.R' (K.b y) 0) (hR y (hU' y hy) ξ hξ)).trans
      (K.R_core y (hU' y hy) ξ hξ).2)
    (fun y hy x => by
      have h2 := K.R'_mem y (hU' y hy) (IX 0 x) (g2b_X_mem J S j F hS hF hβ hc0 hc1 x)
      exact ⟨h2.1, (congrArg (PX 0) h2.2).trans (g2b_pX_iX J S j hS hF hβ hc1 x)⟩)
  refine ⟨_, _, R₁, ⟨⟨K.mem, ?_⟩, mem_univ _⟩, ⟨fun y hy => ?_⟩⟩
  · change K.f q₀ ∈ U₂
    rw [← hq]
    exact hd.mapsTo hqU
  · obtain ⟨φ, h2, h3, -, h4⟩ := K.cov y (hU' y hy)
    have hsh : (TF).sh (K.f y) = g2fsh (R₁.ϕ y) := by
      rw [hM1, ← hmem y hy]
      exact g1ye_sh_mk L S j hD hF hδ0 hβ hc1 _
    refine ⟨φ, h2, h3.trans ?_, fun k hk => ?_⟩
    · rw [← hmem y hy, g1ye_torFam_Psi, hM1]
      refine (g1ye_map_eq_iff _ _).2 ⟨rfl, 0, L.Λ.zero_mem, fun t => ?_⟩
      rw [add_zero]
      exact congrFun (congrArg (g1ya_G hD β hc0 (HC))
        ((g2b_pK_apply S j hD hS hF hδ0 hβ hc0 hc1 (s (K.f y)).down.1.2).trans
          (g1ye_mem_K S j hD hF hδ0 hβ hc1 (s (K.f y))))) t
    · subst hk
      have h5 := h4 (g2dx (FAM) k) (g2dx_mem (FAM) k)
      rw [hsh] at h5
      refine (congrArg (fun x => G2dRel φ _ (g2dTs J₀ (g2fsh (R₁.ϕ (C.data.p k))) 1 x)) ?_).mp h5
      rw [hM2]
      exact (congrArg (HH) (hR _ (hU' _ hy) _ (g2dx_mem (FAM) k))).symm

/-! ## 4. Compositions -/

/-- **A local isomorphism given by isomorphisms of stable maps, followed by a reading, is a
reading.** -/
theorem G2fRd.comp {Ψ' : (gwSub Ob hfin).Uniformizer}
    {C' : G2dCh Ψ' (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)} {V : Set Ψ'.O} {V' : Set Ψ.O}
    (T : LocalIso C'.data.B C.data.B V V')
    (hT : ∀ q ∈ V, ∃ a : Ψ'.Trans Ψ, a.src = q ∧ a.tgt = T.ϕ q ∧
      ∀ k : C'.data.K, C'.data.p k = q →
        G2dRel a.mor.1 (C'.sg a.src (g2dx (FAM) k)) (C.sg a.tgt (g2dx (FAM) (T.Φ k))))
    {U : Set Ψ.O} {U' : Set UU} {R₁ : LocalIso C.data.B (BB) U U'} (hM : (RD) C R₁) :
    (RD) C' (T.trans R₁) := by
  refine ⟨fun q hq => ?_⟩
  obtain ⟨a, h1, h2, h3⟩ := hT q hq.1
  obtain ⟨φ, h4, h5, h6⟩ := hM.rel (T.ϕ q) hq.2
  have hc : φ.1 = a.mor.1.2.1 := by
    rw [h4, ← h2]
    exact (congrArg Subtype.val a.tgt_mor).symm
  refine ⟨GWMor.comp φ a.mor.1, ?_, ?_, fun k hk => ?_⟩
  · refine ((gwGroupoid (torusOmega L J₀ hsq hskew) 1 3 (δ 0)).src_comp φ a.mor.1 hc).trans ?_
    rw [← h1]
    exact congrArg Subtype.val a.src_mor
  · exact ((gwGroupoid (torusOmega L J₀ hsq hskew) 1 3 (δ 0)).tgt_comp φ a.mor.1 hc).trans h5
  · have h7 := h3 k hk
    have h8 := h6 (T.Φ k) ((T.covers k (by rw [hk]; exact hq.1)).trans
      (congrArg T.ϕ hk))
    rw [h1, h2] at h7
    exact h7.comp hc h8

/-! ## 5. The torus charts -/

variable (S j hD hδ0) in
/-- The form of `ξ` over `z` has the value `ν̄⁻¹ H(ξ)`. -/
theorem g2fTor_form (τ₀ τ : G1ybSh) (ξ : (XX) 0) :
    g2dTs J₀ τ 1 (HH (SS 1 (g2b_nb τ₀ τ.1)⁻¹ 0 ξ)) = g2dTs J₀ τ (conj (g2d_nu τ₀ τ)) (HH ξ) := by
  refine congrArg (fun w => (⟨g1yb_surf τ, g2d_ofVal J₀ (g1yb_surf τ) w⟩ :
    G2dSig E)) (funext fun t => ?_)
  rw [inv_one, g2d_mul_one]
  exact (g2d_sop_H J J₀ F hS hF hβ hc0 (HC) _ _ _ t).trans
    (congrArg (fun y => g2d_mul J₀ (g2b_nb τ₀ τ.1)⁻¹ (HH ξ y))
      ((congrArg (fun B => g1yb_sl B t) inv_one).trans (g1yb_sl_one t)))

include hsq in
theorem g2f_nb_inv {b : ℂ} (hb : b ≠ 0) {ξ : (XX) 0}
    (hξ : G1zaCore J F hS hF β c ξ) : SS 1 b 0 (SS 1 b⁻¹ 0 ξ) = ξ := by
  rw [g2d_sop_mul J F hS hF hβ hc0 (HC) hsq, one_mul, mul_inv_cancel₀ hb]
  exact g2d_sop_one J F hS hF hβ hc0 (HC) hξ

/-- The form of `ξ` over the object of `z` corresponds to the one with value `ν̄⁻¹ H(ξ)` under the
identity. -/
theorem g2f_cov_rel (d : ℝ) (z : (TF).Z) {α : StableMap (torusOmega L J₀ hsq hskew) 1 3 d}
    (hα : α = (TF).Psi hsq hskew d z) :
    ∃ φ : GWMor (torusOmega L J₀ hsq hskew) 1 3 d, φ.1 = α ∧ φ.2.1 = (TF).Psi hsq hskew d z ∧
      g1ye_lamM φ = 1 ∧ ∀ h : G1yaT → E,
        G2dRel φ (g2dTs J₀ ((TF).sh z) 1 h) (g2dTs J₀ ((TF).sh z) 1 h) := by
  subst hα
  exact ⟨⟨(TF).Psi hsq hskew d z, (TF).Psi hsq hskew d z, StableMap.Iso.refl _⟩, rfl, rfl,
    Units.ext g1ye_lam_refl, fun h => ⟨_, _, rfl, rfl,
      NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) _⟩⟩

/-- The operators `ξ ↦ w(τ) ξ` depend sc-smoothly on `τ`. -/
theorem g2f_nb_smooth {w : ℂ → ℂ} (hw : ContDiffOn ℝ ∞ w {b : ℂ | 0 < b.re}) :
    IsScSmooth (E := (ScBanach.const ℂ).prod XX) (F := XX) (famDom XX {b : ℂ | 0 < b.re})
      fun p => SS 1 (w p.1) 0 p.2 :=
  g2d_sop_fam J (J₀ := J₀) F hS hF hβ hc0 (HC) 1 g2b_isOpen_re hw (T := fun _ => ScOperator.id XX)
    (g1za_smooth_of_fam g2b_isOpen_re fun n => isScFam_const n _ _)

variable (L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1) in
/-- **A chart over an open set of the family of the tori**, whose bundle has the fibre `X_c` and
the forms with value `ν̄⁻¹ H(ξ)`, `ν = τ + \bar τ₀`, is a covered sc-diffeomorphism with the
parameter `τ` and the operators `ξ ↦ ν̄⁻¹ ξ`. -/
theorem g2f_cov_of {f : Ψ.O → (TF).Z} {g : (TF).Z → Ψ.O} {W : Set (TF).Z}
    (hd : Ψ.P.IsScDiffeoOn (TF).P f g univ W) (ha : ∀ y, (C.a y).down.1 = c)
    (hob : ∀ y, (Ψ.obj y).1 = (TF).Psi hsq hskew (δ 0) (f y)) (τ₀ : G1ybSh)
    (hsg : ∀ y ξ, C.sg y ξ =
      g2dTs J₀ ((TF).sh (f y)) (conj (g2d_nu τ₀ ((TF).sh (f y)))) (HH ξ)) (z : Ψ.O) :
    Nonempty (G2dCov J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin C z) := by
  have h1 := g2b_nb_smooth τ₀
  have h2 : ContDiffOn ℝ ∞ (fun b => (g2b_nb τ₀ b)⁻¹) {b : ℂ | 0 < b.re} :=
    h1.inv fun b hb => g2b_nb_ne τ₀ hb
  have h3 := g2f_nb_smooth (J := J) (F := F) (hS := hS) (hF := hF) (hβ := hβ) (hc0 := hc0)
    (hc1 := hc1) (h0 := h0) (hmono := hmono) (J₀ := J₀) (w := fun b => (g2b_nb τ₀ b)⁻¹) h2
  have h4 := g2f_nb_smooth (J := J) (F := F) (hS := hS) (hF := hF) (hβ := hβ) (hc0 := hc0)
    (hc1 := hc1) (h0 := h0) (hmono := hmono) (J₀ := J₀) (w := g2b_nb τ₀) h1
  exact ⟨{
    U := univ
    U' := W
    f := f
    g := g
    mem := mem_univ _
    diffeo := hd
    b := fun y => ((TF).sh (f y)).1
    B := {b : ℂ | 0 < b.re}
    b_smooth := MPolyfold.IsScSmoothOn.comp (g := fun z => ((TF).sh z).1)
      (g2d_torSh_smooth L S j hD hS hF hδ0 hβ hc0 hc1) hd.isScSmoothOn (mapsTo_univ _ _)
    isOpen := g2b_isOpen_re
    mapsTo := fun y _ => ((TF).sh (f y)).2
    t := id
    t_smooth := contDiffOn_id
    t_pos := fun x hx => hx
    sh_eq := fun _ _ => rfl
    R := fun b => SS 1 (g2b_nb τ₀ b)⁻¹
    R' := fun b => SS 1 (g2b_nb τ₀ b)
    R_smooth := h3
    R'_smooth := h4
    R_core := fun y _ ξ hξ => ⟨g2d_sop_core J J₀ F hS hF hβ hc0 (HC) _ _ _,
      g2f_nb_inv (J := J) (F := F) (hS := hS) (hF := hF) (hβ := hβ) (hc0 := hc0)
        (hc1 := hc1) (hsq := hsq) (g2b_nb_ne τ₀ ((TF).sh (f y)).2)
        ((g2d_mem_L J S j F hS hF hβ hc0 hc1 ξ).1 (by rwa [ha] at hξ))⟩
    R'_mem := fun y _ ξ hξ => ⟨by
      rw [ha]
      exact (g2d_mem_L J S j F hS hF hβ hc0 hc1 _).2
        (g2d_sop_core J J₀ F hS hF hβ hc0 (HC) _ _ _), by
      have h := g2f_nb_inv (J := J) (F := F) (hS := hS) (hF := hF) (hβ := hβ) (hc0 := hc0)
        (hc1 := hc1) (hsq := hsq) (inv_ne_zero (g2b_nb_ne τ₀ ((TF).sh (f y)).2)) hξ
      rwa [_root_.inv_inv] at h⟩
    cov := fun y _ => by
      obtain ⟨φ, h4, h5, h6, h7⟩ := g2f_cov_rel (δ 0) (f y) (hob y)
      refine ⟨φ, h4, h5, h6, fun ξ _ => ?_⟩
      have e := (hsg y ξ).trans (g2fTor_form (J := J) (F := F) (hS := hS) (hF := hF) (hβ := hβ)
        (hc0 := hc0) (hc1 := hc1) (J₀ := J₀) τ₀ ((TF).sh (f y)) ξ).symm
      exact (congrArg (fun s => G2dRel φ s _) e).mpr (h7 _) }⟩

/-- **The torus charts have readings near every point.** -/
theorem g2fTor_rd {τ₀ : G1ybSh} {D : Set G1ybSh} (hsl : G1ybIsSlice τ₀ D)
    (hOb : ∀ z, (TF).sh z ∈ D → (TF).Psi hsq hskew (δ 0) z ∈ Ob) [Nonempty ((TF).OD D)]
    {C : G2dCh ((TF).unif hsq hskew (δ 0) hsl hfin hOb)
      (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)}
    (hC : C = g2dTor (h0 := h0) (hmono := hmono) J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl
      hOb)
    (z : ((TF).unif hsq hskew (δ 0) hsl hfin hOb).O) :
    ∃ (U : Set ((TF).unif hsq hskew (δ 0) hsl hfin hOb).O) (U' : Set UU)
      (R₁ : LocalIso C.data.B (BB) U U'), z ∈ U ∧ (RD) C R₁ :=
  g2f_rd_exists (g2f_cov_of L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1
    (MPolyfold.isScDiffeoOn_subtypeVal (P := (TF).P) ((TF).isOpen_OD hsl))
    (fun _ => by rw [hC]; rfl) (fun _ => rfl) τ₀ (fun _ _ => by rw [hC]; rfl) z).some

/-! ## 6. The points of the node chart with `a ≠ 0` -/

/-- **The node chart has readings near every point with `a ≠ 0`.** -/
theorem g2fNode_rd (hδ : δ 0 < 2 * Real.pi)
    (hN : range (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ) ⊆ Ob)
    (x : gwIsoLF_O S j hD hF hδ0 hβ) (hx : x.down.1.1 ≠ 0) :
    ∃ (U : Set _) (U' : Set UU) (R₁ : LocalIso
      (g2dNode L J hsq hskew S j hD F hS hF hδ0 hδ hβ hfin hN).data.B (BB) U U'),
      g1ydNP L S j hD hF hδ0 hβ x ∈ U ∧
        (RD) (g2dNode L J hsq hskew S j hD F hS hF hδ0 hδ hβ hfin hN) R₁ :=
  g2f_rd_exists (g2dNode_cov L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hx
    ((gwIsoLS_core_iff S j hβ hF hD hδ0 _ _).1 x.down.2).1 hfin hN x rfl).some

end Read

end GWMemoir
