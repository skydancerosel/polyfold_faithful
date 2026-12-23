import GWMemoir.G1ZA2
import GWMemoir.GwIsoQWSc

/-!
# Families of sc-operators of the fibre of the forms through `H^{2+m,δ'_m}(ℝ × S¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, at the self-node of
`sphereNode` along `u ≡ 0` into `Q = E`; `X` is the fibre of the forms (levels `H^{2+m,δ_m}`).

* `G1zaPer G`: a linear map `y ↦ G y` from an sc-Banach space `Y` to maps `ℂ → E`, each
  `i`-periodic, locally `H^{2+m}` when `y` is of level `m`, and for which `y ↦ (G y)(ζ)` is
  continuous.  Examples: the reading `F_{f(x)}` (`g1za_per_read`), the lift to `ℂ` of the glued
  coefficient `⊕̂_a f(x)` (`g1za_per_lift`), and the composites with the real-linear maps `C` of
  `gwIsoO_C` (`G1zaPer.comp`).
* `g1za_In_exists`: `y ↦ ρ(s) e_k*(G y)(s + it)` as an sc-operator `Y → (H^{2+m,δ'_m})_m`.
* `g1za_Out_exists`: `y ↦` the vector with the reading `c(Re ζ) · (G y)(ζ)`, for a smooth `c` with
  compact support, as an sc-operator `Y → X`; `g1za_Ins`: the case of a tuple of functions in
  `H^{2+m,δ'_m}`.
* **`g1za_fam`**, **`g1za_fam_isScFam`**, **`g1za_fam_read`**: for a family `Sh_b` of sc-operators
  of `(H^{2+m,δ'_m})_m` in the class `IsScFam n`, the family `∑_k Ins_k ∘ Sh_b ∘ In_k` is in the
  class,
  and its reading is `c(Re ζ) ∑_k F_k(ζ) e_k` when `F_k` is the continuous periodic representative
  of `Sh_b (In_k y)`.

There is no matching constant, and no term of order zero: over `u ≡ 0` the form is determined by its
value on `∂_s`, a map `ℂ → E`, and parallel transport in `E` is the identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength δ_nonneg Zs val_toBaseOff IsScFam isScFam_const)

/-! ## 1. Periodic readings depending linearly on a vector -/

section Per

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Y : ScBanach}

/-- **Periodic readings**: `y ↦ G y` is linear into maps `ℂ → E`, each `G y` is `i`-periodic and
locally `H^{2+m}` for `y` of level `m`, and the values are continuous in `y ∈ Y₀`. -/
structure G1zaPer (G : Y 0 →ₗ[ℝ] (ℂ → E)) : Prop where
  per : ∀ y ζ (n : ℤ), G y (ζ + n * Complex.I) = G y ζ
  lvl : ∀ m (y : Y m) ζ, SobInvAt sobInv_Lℂ (2 + m) (G (Y.toBase m y)) ζ
  cont : ∀ ζ, Continuous fun y => G y ζ

lemma g1za_Lsymm (ζ : ℂ) : sobInv_Lℂ.symm ζ = (ζ.re, ζ.im) := by simp [sobInv_Lℂ]

/-- A map locally `H^r` on `ℂ`, read on `ℝ × ℝ`. -/
lemma g1za_toCyl {r : ℕ} {g : ℂ → E} (hg : ∀ ζ, SobInvAt sobInv_Lℂ r g ζ) (z : ℝ × ℝ) :
    SobInvAt saGL r (fun q : ℝ × ℝ => g ⟨q.1, q.2⟩) z := by
  have hLp : ∀ p : ℝ × ℝ, sobInv_Lℂ p = ⟨p.1, p.2⟩ := fun p => by
    apply sobInv_Lℂ.symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply, g1za_Lsymm]
  refine ((hg (sobInv_Lℂ z)).comp (L₁ := saGL) (ψ := fun p => sobInv_Lℂ p)
    (φ := fun ζ => sobInv_Lℂ.symm ζ) (w := z) rfl
    (Eventually.of_forall fun p => ⟨sobInv_Lℂ.contDiff.contDiffAt, by simp,
      (sobInv_Lℂ.symm : ℂ →L[ℝ] ℝ × ℝ).differentiableAt⟩)).congr
    (Eventually.of_forall fun p => ?_)
  simp only [comp_apply, hLp]

/-- `C(ζ + ni) = C ζ + ni` for the real-linear maps `C` of `gwIsoO_C`. -/
lemma g1za_C_add (P P' : GwIsoTP) (ζ : ℂ) (n : ℤ) :
    gwIsoO_C P P' (ζ + n * Complex.I) = gwIsoO_C P P' ζ + n * Complex.I := by
  simp only [gwIsoO_C, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  ring

lemma g1za_C_contDiff (P P' : GwIsoTP) : ContDiff ℝ ∞ (gwIsoO_C P P') := by
  have h : ContDiff ℝ ∞ fun ζ : ℂ => (ζ.re : ℂ) :=
    Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
  exact contDiff_id.add (h.mul contDiff_const)

/-- Local `H^r` is invariant under the maps `C`. -/
lemma g1za_C_sobInvAt (P P' : GwIsoTP) {r : ℕ} {g : ℂ → E}
    (hg : ∀ ζ, SobInvAt sobInv_Lℂ r g ζ) (ζ : ℂ) :
    SobInvAt sobInv_Lℂ r (fun ζ => g (gwIsoO_C P P' ζ)) ζ :=
  (hg (gwIsoO_C P P' ζ)).comp (L₁ := sobInv_Lℂ) (ψ := gwIsoO_C P P') (φ := gwIsoO_C P' P) (w := ζ)
    rfl (Eventually.of_forall fun ξ => ⟨(g1za_C_contDiff P P').contDiffAt, gwIsoO_C_C P P' ξ,
      ((g1za_C_contDiff P' P).differentiable (by simp)).differentiableAt⟩)

/-- Composition with `C`. -/
def g1za_compC (P P' : GwIsoTP) (G : Y 0 →ₗ[ℝ] (ℂ → E)) : Y 0 →ₗ[ℝ] (ℂ → E) where
  toFun y ζ := G y (gwIsoO_C P P' ζ)
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

lemma G1zaPer.comp {G : Y 0 →ₗ[ℝ] (ℂ → E)} (h : G1zaPer G) (P P' : GwIsoTP) :
    G1zaPer (g1za_compC P P' G) where
  per y ζ n := (congrArg (G y) (g1za_C_add P P' ζ n)).trans (h.per y _ n)
  lvl m y ζ := g1za_C_sobInvAt P P' (h.lvl m y) ζ
  cont _ := h.cont _

end Per

/-! ## 2. The operators in and out -/

section Ops

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (δs : ℕ → ℝ) (h0' : 0 ≤ δs 0) (hmono' : StrictMono δs)
variable {Y : ScBanach} {G : Y 0 →ₗ[ℝ] (ℂ → E)}

local notation "nE" => Module.finrank ℝ E
local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "ZZ" => Zs δs h0' hmono' 2

/-- The function `ρ_{S₁}(s) e_k*(g(s + it))`. -/
def g1za_InF (S₁ : ℝ) (g : ℂ → E) (k : Fin nE) (p : ℝ × ℝ) : ℝ :=
  gwIsoQ_rho S₁ p.1 * crd k (g ⟨p.1, p.2⟩)

/-- **The coordinate `k` of a periodic reading, cut off at `|s| ≤ S₁ + 1`, as an sc-operator into
the scale `H^{2+m,δ'_m}(ℝ × S¹)`.** -/
theorem g1za_In_exists (hG : G1zaPer G) (S₁ : ℝ) (k : Fin nE) :
    ∃ T : ScOperator Y ZZ, ∀ y,
      (valCLM 2 (δ_nonneg δs h0' hmono' 0) (T 0 y) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        g1za_InF S₁ (G y) k := by
  refine g1za_exists_opZ δs h0' hmono' (fun y => g1za_InF S₁ (G y) k) (fun y y' x => ?_)
    (fun c y x => ?_) (fun m y => ?_) fun x => ?_
  · simp only [g1za_InF, map_add, Pi.add_apply, mul_add]
  · simp only [g1za_InF, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · have hper : ∀ s t (n : ℤ), g1za_InF S₁ (G (Y.toBase m y)) k (s, t + n) =
        g1za_InF S₁ (G (Y.toBase m y)) k (s, t) := fun s t n => by
      have e : (⟨s, t + n⟩ : ℂ) = ⟨s, t⟩ + n * Complex.I := Complex.ext (by simp) (by simp)
      simp only [g1za_InF]
      rw [e, hG.per]
    have hF0 : ∀ x : ℝ × ℝ, x.1 ∉ Icc (-(S₁ + 1)) (S₁ + 1) →
        g1za_InF S₁ (G (Y.toBase m y)) k x = 0 := fun x hx => by
      rw [g1za_InF, gwIsoQ_rho_zero_of_notMem hx, zero_mul]
    have hreg : ∀ z, SobInvAt saGL (2 + m) (g1za_InF S₁ (G (Y.toBase m y)) k) z := fun z =>
      (gwIsoIR_sobInvAt_clm (g1za_toCyl (hG.lvl m y) z) (crdL k)).smul
        (h := fun p : ℝ × ℝ => gwIsoQ_rho S₁ p.1)
        (Eventually.of_forall fun _ => ((gwIsoQ_rho_contDiff S₁).comp contDiff_fst).contDiffAt)
    exact gwIsoIL_good_per hper hF0 hreg (δ_nonneg δs h0' hmono' m)
  · exact continuous_const.mul ((crdL k).continuous.comp (hG.cont ⟨x.1, x.2⟩))

/-- The reading `c(Re ζ) G(ζ)`. -/
def g1za_cut (c : ℝ → ℝ) (g : ℂ → E) (ζ : ℂ) : E := c ζ.re • g ζ

lemma g1za_cut_per {c : ℝ → ℝ} {g : ℂ → E} (hg : ∀ ζ (n : ℤ), g (ζ + n * Complex.I) = g ζ)
    (ζ : ℂ) (n : ℤ) : g1za_cut c g (ζ + n * Complex.I) = g1za_cut c g ζ := by
  simp [g1za_cut, hg]

lemma g1za_spl_add (g g' : ℂ → E) : g1za_spl (g + g') = g1za_spl g + g1za_spl g' := by
  funext y
  simp only [g1za_spl, Pi.add_apply]
  split_ifs <;> simp

lemma g1za_spl_smul (c : ℝ) (g : ℂ → E) : g1za_spl (c • g) = c • g1za_spl g := by
  funext y
  simp only [g1za_spl, Pi.smul_apply]
  split_ifs <;> simp

/-- **The vector with the reading `c(Re ζ) (G y)(ζ)`, as an sc-operator `Y → X`**, for a smooth `c`
vanishing for `|x| ≥ R`. -/
theorem g1za_Out_exists (hG : G1zaPer G) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {R : ℝ}
    (hR : ∀ x, R ≤ |x| → c x = 0) :
    ∃ T : ScOperator Y XX, ∀ y, g1za_f J F hS hF (T 0 y) = g1za_spl (g1za_cut c (G y)) := by
  let L : Y 0 →ₗ[ℝ] (S2 → E) :=
    { toFun := fun y => g1za_spl (g1za_cut c (G y))
      map_add' := fun y y' => by
        rw [← g1za_spl_add]
        congr 1
        funext ζ
        simp only [g1za_cut, map_add, Pi.add_apply, smul_add]
      map_smul' := fun r y => by
        rw [RingHom.id_apply, ← g1za_spl_smul]
        congr 1
        funext ζ
        simp only [g1za_cut, map_smul, Pi.smul_apply, smul_comm r] }
  refine g1za_exists_op J F hS hF (R := R) L (fun m y => ?_) fun x => ?_
  · refine g1za_spl_mem (fun ζ n => g1za_cut_per (hG.per _) ζ n) (fun ζ => ?_) fun ζ hζ => ?_
    · exact (hG.lvl m y ζ).smul (h := fun ζ : ℂ => c ζ.re)
        (Eventually.of_forall fun _ => (hc.comp Complex.reCLM.contDiff).contDiffAt)
    · rw [g1za_cut, hR _ hζ, zero_smul]
  · by_cases h : x = pt 2 ∨ x = -pt 2
    · have e : (fun y => L y x) = fun _ => 0 := funext fun y => if_pos h
      rw [e]; exact continuous_const
    · have e : (fun y => L y x) = fun y => g1za_cut c (G y)
          (-(Complex.log (nodeU_chart x)) / (2 * Real.pi)) := funext fun y => if_neg h
      rw [e]; exact (hG.cont _).const_smul _

/-- The reading `h ↦ h̃(ζ) e_k` of a function in `H^{2+m,δ'_m}`, `h̃` its continuous periodic
representative. -/
def g1za_repL (k : Fin nE) : ZZ 0 →ₗ[ℝ] (ℂ → E) where
  toFun h ζ := gwIsoQ_repH (hδ := δ_nonneg δs h0' hmono' 0) h (ζ.re, ζ.im) •
    Module.finBasis ℝ E k
  map_add' h h' := funext fun ζ => (congrArg (· • Module.finBasis ℝ E k)
    (congrFun (gwIsoQ_repH_add (hδ := δ_nonneg δs h0' hmono' 0) h h') (ζ.re, ζ.im))).trans
      (add_smul _ _ _)
  map_smul' r h := funext fun ζ => (congrArg (· • Module.finBasis ℝ E k)
    (congrFun (gwIsoQ_repH_smul (hδ := δ_nonneg δs h0' hmono' 0) r h) (ζ.re, ζ.im))).trans
      (mul_smul _ _ _)

theorem g1za_per_rep (k : Fin nE) : G1zaPer (g1za_repL (E := E) δs h0' hmono' k) where
  per h ζ n := by
    have := gwIsoQ_rep_perInt (gwIsoQ_repH_per (hδ := δ_nonneg δs h0' hmono' 0) h) ζ.re ζ.im n
    refine congrArg (· • Module.finBasis ℝ E k) (Eq.trans ?_ this)
    congr 1
    exact Prod.ext (by simp) (by simp)
  lvl m u ζ := by
    have h1 : ∀ z, SobInvAt saGL (2 + m)
        (gwIsoQ_repH (hδ := δ_nonneg δs h0' hmono' 0) ((ZZ).toBase m u)) z := fun z =>
      gwIsoQOS_rep_sobInvAt (hδ := δ_nonneg δs h0' hmono' m) u (gwIsoQ_repH_continuous _)
        (gwIsoQ_repH_per _)
        ((g1za_ae_of_eq (val_toBaseOff 2 δs h0' hmono' m u)).symm.trans (gwIsoQ_repH_ae _)) z
    have h2 := (h1 (sobInv_Lℂ.symm ζ)).comp (L₁ := sobInv_Lℂ)
      (ψ := fun ξ => sobInv_Lℂ.symm ξ) (φ := fun p => sobInv_Lℂ p) (w := ζ) rfl
      (Eventually.of_forall fun ξ => ⟨sobInv_Lℂ.symm.contDiff.contDiffAt, by simp,
        (sobInv_Lℂ : (ℝ × ℝ) →L[ℝ] ℂ).differentiableAt⟩)
    refine (gwIsoIR_sobInvAt_clm h2
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Module.finBasis ℝ E k))).congr
      (Eventually.of_forall fun ξ => ?_)
    simp only [comp_apply, g1za_Lsymm, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]
    rfl
  cont ζ := (gwIsoQ_repCLM (δ_nonneg δs h0' hmono' 0) (ζ.re, ζ.im)).continuous.smul
    continuous_const

end Ops

/-! ## 3. The families -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (δs : ℕ → ℝ) (h0' : 0 ≤ δs 0) (hmono' : StrictMono δs)
variable {Y : ScBanach} {G : Y 0 →ₗ[ℝ] (ℂ → E)} (hG : G1zaPer G) (S₁ : ℝ)
  {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {R : ℝ} (hR : ∀ x, R ≤ |x| → c x = 0)

local notation "nE" => Module.finrank ℝ E
local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "ZZ" => Zs δs h0' hmono' 2

/-- `In_k`: the coordinate `k` of the reading `G y`. -/
def g1za_In (k : Fin nE) : ScOperator Y ZZ := (g1za_In_exists δs h0' hmono' hG S₁ k).choose

lemma g1za_In_ae (k : Fin nE) (y : Y 0) :
    (valCLM 2 (δ_nonneg δs h0' hmono' 0) (g1za_In δs h0' hmono' hG S₁ k 0 y) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] g1za_InF S₁ (G y) k :=
  (g1za_In_exists δs h0' hmono' hG S₁ k).choose_spec y

/-- The vector with the reading `c(Re ζ) (G y)(ζ)`. -/
def g1za_Out : ScOperator Y XX := (g1za_Out_exists J F hS hF hG hc hR).choose

lemma g1za_Out_f (y : Y 0) :
    g1za_f J F hS hF ((g1za_Out J F hS hF hG hc hR : ScOperator Y XX) 0 y) =
      g1za_spl (g1za_cut c (G y)) :=
  (g1za_Out_exists J F hS hF hG hc hR).choose_spec y

/-- `Ins_k`: the vector with the reading `c(Re ζ) h̃(ζ) e_k`. -/
def g1za_Ins (k : Fin nE) : ScOperator ZZ XX :=
  g1za_Out J F hS hF (g1za_per_rep (E := E) δs h0' hmono' k) hc hR

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The family `∑_k Ins_k ∘ Sh_b ∘ In_k`.** -/
def g1za_fam (Sh : W → ScOperator ZZ ZZ) (b : W) : ScOperator Y XX :=
  gwIsoQW_sumOp nE fun k => (g1za_Ins J F hS hF δs h0' hmono' hc hR k).comp
    ((Sh b).comp (g1za_In δs h0' hmono' hG S₁ k))

/-- **The family is in the class `IsScFam n`** when `Sh` is. -/
theorem g1za_fam_isScFam {n : ℕ} {B : Set W} {Sh : W → ScOperator ZZ ZZ}
    (h : IsScFam n W ZZ ZZ B Sh) :
    IsScFam n W Y XX B (g1za_fam J F hS hF δs h0' hmono' hG S₁ hc hR Sh) :=
  gwIsoQW_isScFam_sum n nE fun _ => h.sandwich _ _

/-- **The reading of the family**: `c(Re ζ) ∑_k F_k(ζ) e_k` for continuous periodic
representatives `F_k` of `Sh_b (In_k y)`. -/
theorem g1za_fam_read {Sh : W → ScOperator ZZ ZZ} {b : W} {y : Y 0} {Φ : Fin nE → ℝ × ℝ → ℝ}
    (hΦ : ∀ k, Continuous (Φ k)) (hper : ∀ k s t, Φ k (s, t + 1) = Φ k (s, t))
    (hae : ∀ k, (valCLM 2 (δ_nonneg δs h0' hmono' 0)
      (Sh b 0 (g1za_In δs h0' hmono' hG S₁ k 0 y)) : ℝ × ℝ → ℝ) =ᵐ[cyl] Φ k) :
    g1za_f J F hS hF
        ((g1za_fam J F hS hF δs h0' hmono' hG S₁ hc hR Sh b : ScOperator Y XX) 0 y) =
      g1za_spl (g1za_cut c fun ζ => ∑ k, Φ k (ζ.re, ζ.im) • Module.finBasis ℝ E k) := by
  rw [g1za_fam, gwIsoQW_sumOp_apply, ← g1za_fL_apply, map_sum]
  have h1 : ∀ k, g1za_fL J F hS hF
      (((g1za_Ins J F hS hF δs h0' hmono' hc hR k : ScOperator ZZ XX).comp
      ((Sh b).comp (g1za_In δs h0' hmono' hG S₁ k))) 0 y) =
      g1za_spl (g1za_cut c fun ζ => Φ k (ζ.re, ζ.im) • Module.finBasis ℝ E k) := fun k => by
    rw [g1za_fL_apply, ScOperator.comp_apply, ScOperator.comp_apply, g1za_Ins, g1za_Out_f]
    congr 1
    have e : gwIsoQ_repH (hδ := δ_nonneg δs h0' hmono' 0)
        (Sh b 0 (g1za_In δs h0' hmono' hG S₁ k 0 y)) = Φ k :=
      gwIsoQ_repH_eq (hΦ k) (hper k) (hae k)
    funext ζ
    simp only [g1za_cut]
    congr 1
    exact congrArg (· • Module.finBasis ℝ E k) (congrFun e (ζ.re, ζ.im))
  rw [Finset.sum_congr rfl fun k _ => h1 k]
  funext x
  rw [Finset.sum_apply]
  simp only [g1za_spl, g1za_cut]
  split_ifs
  · exact Finset.sum_const_zero
  · exact Finset.smul_sum.symm

end Fam

/-! ## 4. The reading and the lift of the glued coefficient -/

section Lift

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)

local notation "XX" => G1zaX J δ h0 hmono hS hF

/-- The reading `F_{f(x)}(ζ) = f(x)(χ⁻¹(e^{-2πζ}))`. -/
def g1za_R : (XX) 0 →ₗ[ℝ] (ℂ → E) where
  toFun x := gwIsoFHG_F (g1za_f J F hS hF x)
  map_add' x y := by
    funext ζ
    exact congrFun ((g1za_fL J F hS hF).map_add x y) _
  map_smul' c x := by
    funext ζ
    exact congrFun ((g1za_fL J F hS hF).map_smul c x) _

lemma g1za_F_per (f : S2 → E) (ζ : ℂ) (n : ℤ) :
    gwIsoFHG_F f (ζ + n * Complex.I) = gwIsoFHG_F f ζ := gwIsoQ_Hhat_add_intI f ζ n

/-- **The reading is a periodic reading.** -/
theorem g1za_per_read : G1zaPer (g1za_R J F hS hF (δ := δ) (h0 := h0) (hmono := hmono)) where
  per x ζ n := g1za_F_per (g1za_f J F hS hF x) ζ n
  lvl m x ζ := by
    have h := gwIsoFHG_chi (f := g1za_f J F hS hF ((XX).toBase m x))
      (fun y h2 hn => g1za_f_hloc J F hS hF m x h2 hn) (Complex.exp_ne_zero (-2 * Real.pi * ζ))
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    refine (gwIsoG_sobInvAt_exp (c := -2 * Real.pi) (d := 0) (ζ₀ := ζ)
      (mul_ne_zero (by norm_num) hpi) (by simpa using h)).congr (Eventually.of_forall fun ξ => ?_)
    simp only [add_zero]
    rfl
  cont ζ := (g1za_ev J F hS hF _).continuous

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **The lift to `ℂ` of the glued coefficient** `⊕̂_a f(x)`. -/
def g1za_L (β : ℝ → ℝ) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : (XX) 0 →ₗ[ℝ] (ℂ → E) where
  toFun x := gwIsoG_lift β ha0 ha (g1za_f J F hS hF x)
  map_add' x y := by
    have e : g1za_f J F hS hF (x + y) = g1za_f J F hS hF x + g1za_f J F hS hF y :=
      (g1za_fL J F hS hF).map_add x y
    funext ζ
    rw [e]
    exact congrFun (gwIsoIC_u_add (β := β) (a := a) _ _) _
  map_smul' c x := by
    have e : g1za_f J F hS hF (c • x) = c • g1za_f J F hS hF x :=
      (g1za_fL J F hS hF).map_smul c x
    funext ζ
    rw [e]
    exact congrFun (gwIsoIC_u_smul (β := β) (a := a) c _) _

lemma g1za_L_apply (x : (XX) 0) (ζ : ℂ) :
    g1za_L J F hS hF β ha0 ha x ζ = gwIsoG_lift β ha0 ha (g1za_f J F hS hF x) ζ := rfl

include hβ in
/-- **The lift of `⊕̂_a f(x)` is a periodic reading.** -/
theorem g1za_per_lift :
    G1zaPer (g1za_L J F hS hF β ha0 ha (δ := δ) (h0 := h0) (hmono := hmono)) where
  per x ζ n := gwIsoIS_W_add (ha0 := ha0) (ha := ha)
    (fun y => gwIsoG_u β a (g1za_f J F hS hF x) y) ζ _ (gwIsoIS_pi_intI n)
  lvl m x ζ := gwIsoFHG_sobInvAt_lift (fun y h2 hn => g1za_f_hloc J F hS hF m x h2 hn) ha0 ha hβ ζ
  cont ζ := by
    have hev : ∀ y, Continuous fun x : (XX) 0 => g1za_f J F hS hF x y := fun y =>
      (g1za_ev J F hS hF y).continuous
    change Continuous fun x : (XX) 0 => gwIsoG_u β a (g1za_f J F hS hF x) _
    rcases (gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ) with p | z
    · exact hev p.1
    · simp only [gwIsoG_u_cyl]
      exact ((hev _).const_smul _).add ((hev _).const_smul _)

/-- The lift is invariant under the lattice `iℤ + λ_aℤ`. -/
lemma g1za_L_inv (x : (XX) 0) (ζ d : ℂ) (hd : gwIsoT_pi (gwIsoT_P a) d = 0) :
    g1za_L J F hS hF β ha0 ha x (ζ + d) = g1za_L J F hS hF β ha0 ha x ζ :=
  gwIsoIS_W_add (ha0 := ha0) (ha := ha) (fun y => gwIsoG_u β a (g1za_f J F hS hF x) y) ζ d hd

/-! ## 5. The hat core over `a` -/

/-- **`x` lies in the hat core over `a`**: `⊖̂_a f(x) = 0`. -/
def G1zaCore (β : ℝ → ℝ) (a : ℂ) (x : (XX) 0) : Prop := GwIsoFHGAnti β a (g1za_f J F hS hF x)

lemma g1za_f_pt2 (x : (XX) 0) : g1za_f J F hS hF x (pt 2) = 0 := g1za_rd_pt2 J F x.1

lemma g1za_f_neg (x : (XX) 0) : g1za_f J F hS hF x (-pt 2) = 0 := g1za_rd_neg J F x.1

lemma g1za_core_dom {x : (XX) 0} (hx : G1zaCore J F hS hF β a x) :
    g1za_f J F hS hF x ∈ gwIsoFHG_dom β a 2 :=
  ⟨g1za_f_pt2 J F hS hF x, g1za_f_neg J F hS hF x,
    fun y h2 hn => by
      have := g1za_f_hloc J F hS hF 0 x h2 hn
      exact this, hx⟩

include hβ ha0 ha in
/-- **A vector of the hat core over `a` is determined by the lift of `⊕̂_a f(x)`.** -/
theorem g1za_core_ext {x y : (XX) 0} (hx : G1zaCore J F hS hF β a x)
    (hy : G1zaCore J F hS hF β a y)
    (h : g1za_L J F hS hF β ha0 ha x = g1za_L J F hS hF β ha0 ha y) : x = y := by
  refine g1za_f_inj J F hS hF ?_
  have hinj := gwIsoFHG_glue_injective (E := E) hβ ha0 ha (k := 2)
    (a₁ := ⟨_, g1za_core_dom J F hS hF hx⟩) (a₂ := ⟨_, g1za_core_dom J F hS hF hy⟩)
    (Subtype.ext (funext fun p => ?_))
  · exact congrArg Subtype.val hinj
  · obtain ⟨ζ, hζ⟩ := gwIsoT_pi_surjective (gwIsoT_P a) (gwIsoT_e ha0 ha p)
    have := congrFun h ζ
    rw [g1za_L_apply, g1za_L_apply, gwIsoG_lift, gwIsoG_lift, hζ] at this
    have e : (gwIsoT_e ha0 ha).symm (gwIsoT_e ha0 ha p) = p := (gwIsoT_e ha0 ha).symm_apply_apply p
    exact (congrArg (gwIsoG_u β a _) e).symm.trans (this.trans (congrArg (gwIsoG_u β a _) e))

/-- A lattice-invariant map `ℂ → E` is the lift of a map on `S_a`. -/
lemma g1za_desc {H : ℂ → E} (hH : ∀ ζ d, gwIsoT_pi (gwIsoT_P a) d = 0 → H (ζ + d) = H ζ) :
    ∃ w : (gwIsoT_surf ha0 ha).S → E, gwIsoIS_W ha0 ha w = H := by
  choose l hl using fun x : gwIsoT_Sa a =>
    gwIsoT_pi_surjective (gwIsoT_P a) (gwIsoT_e ha0 ha x)
  refine ⟨fun x => H (l x), funext fun ζ => ?_⟩
  set x := (gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ) with hx
  have h1 : gwIsoT_pi (gwIsoT_P a) (l x) = gwIsoT_pi (gwIsoT_P a) ζ := by
    rw [hl, hx, Equiv.apply_symm_apply]
  have h2 := hH ζ (l x - ζ) (by rw [map_sub, h1, sub_self])
  rw [add_sub_cancel] at h2
  exact h2

include hβ in
/-- **The vector with the reading `m_a(Re ζ) H(ζ)`**, for `H` invariant under `iℤ + λ_aℤ`, lies in
the hat core over `a`, and the lift of its glued coefficient is `H`. -/
theorem g1za_spl_lift {H : ℂ → E}
    (hH : ∀ ζ d, gwIsoT_pi (gwIsoT_P a) d = 0 → H (ζ + d) = H ζ) {x : (XX) 0}
    (hx : g1za_f J F hS hF x = g1za_spl (g1za_cut (gwIsoIS_m β (glLength a)) H)) :
    G1zaCore J F hS hF β a x ∧ g1za_L J F hS hF β ha0 ha x = H := by
  obtain ⟨w, rfl⟩ := g1za_desc ha0 ha hH
  have e : g1za_f J F hS hF x = gwIsoFHG_spl ha0 ha β w := by
    rw [hx]; funext y; rfl
  constructor
  · rw [G1zaCore, e]; exact gwIsoFHG_spl_anti hβ
  · funext ζ
    rw [g1za_L_apply, e]
    exact gwIsoFHG_glue_spl hβ _

end Lift

end GWMemoir
