import GWMemoir.G3D4
import GWMemoir.G3B6
import GWMemoir.G3C4

/-!
# The local branches of the multisection are transversal

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (p. 96), Theorem 4.6;
2021 book, Definitions 15.1.7 and 15.2.1, for the null-homotopic stable maps of genus `1` into
`E/Λ`, `dim E = 2`, and the branches `t β b` with `b = g3Br` (`GWMemoir.G3B6`).

* `g3d_read_val`: the values of `b` in a reading of a chart (`GWMemoir.G2F5`).
* `g3d_Pb_cont`, `g3d_node_coef`: over `a = 0` no multiple of a value of `b` other than `0` is a
  value of `∂̄_{J₀}`.
* `g3d_read_zero`: in a reading `∂̄_{J₀}` agrees with a real multiple of a value only where it
  is `0`.
* **`g3d_onto_chart`**: the derivatives of `∂̄_{J₀} - s_l` are onto, in one chart, for local
  sc⁺-sections `s_l` with values of the multisection.
* `g3d_eq_zero`: if `∂̄_{J₀}` agrees at `q` with `r` times a value of `b`, `r` real, then
  `∂̄_{J₀}` is `0` at `q` and the domain has no nodes if `r ≠ 0`.
* **`g3Br_transv`**: for `t ≠ 0` and a cut-off function `β` for the solution set, the derivative of
  `∂̄_{J₀} - t β s_l` is onto at every point over which `∂̄_{J₀}` is a value of `t β b`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The values in a reading -/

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

local notation "KK" => g1ya_K S j hD hS hF hδ0 hβ hc0 hc1
local notation "XK" => g1za_XK J S j h0 hmono hS hF hβ hc1
local notation "RK" => g2b_rdK S j hD hS hF hδ0 hβ hc0 hc1
local notation "RX" => g2b_rdX J S j (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1
local notation "HX" => g2b_HX J S j (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ
local notation "UU" => g2b_dom (KK)
local notation "hU" => relOpen_of_isOpen (g2b_isOpen_dom (Y := KK))
local notation "u0" => g2b_o0 S j hD hS hF hδ0 hβ hc0 hc1
local notation "BB" => LocalBundle.bundle (XK) hU u0
local notation "SEC" => LocalBundle.sec (U := UU) (g2b_sec (RK) (RX) J₀)
local notation "RD" => G2fRd L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1

variable {L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1}
variable {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {Ψ : (gwSub Ob hfin).Uniformizer} {C : G2dCh Ψ (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)}

/-- A vector over `q` which is, for every isomorphism of its domain with a torus, the pull-back of
one of the forms `g3Form N J₀ e₀ τ l`. -/
def G3dVal (N : G3Num) (e₀ : E) (J₀ : E →L[ℝ] E) (C : G2dCh Ψ (FAM)) (q : Ψ.O)
    (v : C.data.rep.L q) : Prop :=
  ∀ (τ : G1ybSh) (u : (Ψ.obj q).1.dom.Iso (g1yb_surf τ)), ∃ l,
    C.sg q v.1.down = ⟨(Ψ.obj q).1.dom, u.pullbackForm (g3Form N J₀ e₀ τ l)⟩

/-- **The value of a vector in a reading.** -/
theorem g3d_read_val {U : Set Ψ.O} {U' : Set UU} {M : LocalIso C.data.B (BB) U U'}
    (hM : (RD) C M) (N : G3Num) (e₀ : E) {q : Ψ.O} (hq : q ∈ U) {v : C.data.rep.L q}
    (hv : G3dVal N e₀ J₀ C q v) :
    ∃ l, ∀ t, HX (M.Φ (C.data.lift q v)).2 t =
      N.kap (g2fsh (M.ϕ q)) t • g2d_mul J₀ (conj (N.br (g2fsh (M.ϕ q)) l)) e₀ := by
  obtain ⟨⟨α, α', f⟩, h1, h2, h3⟩ := hM.rel q hq
  change α = _ at h1
  change α' = _ at h2
  subst h1 h2
  obtain ⟨l, hl⟩ := hv (g2fsh (M.ϕ q)) f.φ
  have h4 := h3 (C.data.lift q v) (C.data.p_lift q v)
  rw [g2b_lift_x, hl] at h4
  have h5 : G2dRel (⟨_, _, f⟩ : GWMor (torusOmega L J₀ hsq hskew) 1 3 (δ 0))
      ⟨(Ψ.obj q).1.dom, f.φ.pullbackForm (g3Form N J₀ e₀ (g2fsh (M.ϕ q)) l)⟩
      (g2dTs J₀ (g2fsh (M.ϕ q)) 1 fun t =>
        N.kap (g2fsh (M.ϕ q)) t • g2d_mul J₀ (conj (N.br (g2fsh (M.ϕ q)) l)) e₀) := by
    refine ⟨_, _, rfl, ?_, rfl⟩
    refine congrArg (fun w => (⟨g1yb_surf (g2fsh (M.ϕ q)),
      g2d_ofVal J₀ (g1yb_surf (g2fsh (M.ϕ q))) w⟩ : G2dSig E)) (funext fun t => ?_)
    rw [inv_one, g2d_mul_one]
  exact ⟨l, congrFun (g2dTs_inj hsq one_ne_zero (h4.unique h5))⟩

/-- A reading is linear on the fibres. -/
lemma g3d_read_smul {U : Set Ψ.O} {U' : Set UU} (M : LocalIso C.data.B (BB) U U') {q : Ψ.O}
    (hq : q ∈ U) (r : ℝ) (v : C.data.rep.L q) :
    (M.Φ (C.data.lift q (r • v))).2 = r • (M.Φ (C.data.lift q v)).2 := by
  have h1 := (M.fiber_linear q (M.ϕ q) hq rfl).map_smul r ((C.data.fiber q).symm v)
  have h2 := congrArg (LocalBundle.fibEquiv (U := UU) (F := XK) (M.ϕ q)) h1
  rw [(LocalBundle.isLinearMap_fibEquiv (F := XK) (M.ϕ q)).map_smul, ← map_smul] at h2
  exact h2

/-- **`∂̄_{J₀}` agrees with a real multiple of a value only where it is `0`**, over a reading. -/
theorem g3d_read_zero {U : Set Ψ.O} {U' : Set UU} {M : LocalIso C.data.B (BB) U U'}
    (hM : (RD) C M) {g : ∀ q, C.data.rep.L q} (hg : G2dCR C (torusJ L J₀ hsq) g) (N : G3Num)
    {e₀ : E} (he : e₀ ≠ 0) {q : Ψ.O} (hq : q ∈ U) {v : C.data.rep.L q}
    (hv : G3dVal N e₀ J₀ C q v) (r : ℝ) (h : g q = r • v) : g q = 0 := by
  obtain ⟨l, hl⟩ := g3d_read_val hM N e₀ hq hv
  obtain ⟨φ, h1, h2, h3⟩ := hM.rel q hq
  refine (g3d_chart_zero hg N he (g2fsh (M.ϕ q)) l r _ q φ h1 h2 ?_).2
  have h4 := h3 (C.data.lift q (r • v)) (C.data.p_lift q _)
  rw [g2b_lift_x] at h4
  rw [h]
  have h5 : g2dTs J₀ (g2fsh (M.ϕ q)) 1 (HX (M.Φ (C.data.lift q (r • v))).2) =
      ⟨g1yb_surf (g2fsh (M.ϕ q)), r • g3Form N J₀ e₀ (g2fsh (M.ϕ q)) l⟩ := by
    refine congrArg (Sigma.mk (g1yb_surf (g2fsh (M.ϕ q)))) (funext fun x => ?_)
    refine ContinuousLinearMap.ext fun w => ?_
    rw [Pi.smul_apply, smul_apply, g3Form, g2d_ofVal_apply, g2d_ofVal_apply,
      inv_one, g2d_mul_one, g3d_read_smul M hq, map_smul]
    refine Eq.trans ?_ (map_smul (g2d_mul J₀ (conj (gwIsoT_E.symm w))) r _)
    exact congrArg (fun y => g2d_mul J₀ (conj (gwIsoT_E.symm w)) (r • y)) (hl x)
  rw [← h5]
  exact h4

/-- The points `(τ, e)`, `e` a constant map, are smooth. -/
lemma g3d_const_smooth {Y : ScBanach} {R : Y 0 →ₗ[ℝ] (G1yaT → E)} (hY : G2bRd Y 3 R)
    {x : g2b_dom Y} {e : E} (hx : R x.1.2 = fun _ => e) :
    (x : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth := by
  refine (parDom ℂ Y).mem_smooth_iff.2 fun m => ⟨((x.1.1, hY.cst m e) : (parDom ℂ Y) m), ?_⟩
  rw [parDom_toBase]
  exact Prod.ext rfl (hY.inj ((hY.cst_rd m e).trans hx.symm))

variable (hsq hskew) in
/-- **The derivatives of `∂̄_{J₀} - s_l` are onto**, in one chart, at a point `q` over which
`∂̄_{J₀}` is `0`, for local sc⁺-sections `s_l` whose values near `q` are multiples `r v` of vectors
`v` of the multisection, `r ≠ 0` fixed, and all `l` with `s_l(q) = 0`; `dim E = 2`. -/
theorem g3d_onto_chart {U : Set Ψ.O} {U' : Set UU} {M : LocalIso C.data.B (BB) U U'}
    (hM : (RD) C M) {g : ∀ q, C.data.rep.L q} (hg : G2dCR C (torusJ L J₀ hsq) g) (N : G3Num)
    {e₀ : E} (he₀ : e₀ ≠ 0) (hE : finrank ℝ E = 2) {q : Ψ.O} (hq : q ∈ U) (hq0 : g q = 0)
    {ι : Type*} {s : ι → Ψ.O → C.data.K} {V V₁ : Set Ψ.O} (hV : IsOpen V) (hqV : q ∈ V)
    (hs : ∀ m, C.data.B.IsScPlusSectionOn (s m) V) (hV₁ : IsOpen V₁) (hqV₁ : q ∈ V₁)
    {r : ℝ} (hr : r ≠ 0)
    (hval : ∀ m, ∀ q' ∈ V ∩ V₁, ∃ v, G3dVal N e₀ J₀ C q' v ∧ s m q' = C.data.lift q' (r • v))
    (hex : ∃ m, s m q = C.data.lift q (g q)) :
    ∃ c : StrongBundleChart Ψ.P C.data.p, C.data.B.IsChart c ∧ c.φ.source ⊆ V ∧ q ∈ c.φ.source ∧
      ∀ m, s m q = C.data.lift q (g q) →
        G3cOnto c (fun q => C.data.lift q (g q)) (s m) q := by
  obtain ⟨e, hx⟩ := g2fRd_const L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1 hg hM hq hq0
  have he := g3d_const_smooth (RK) hx
  have hread : ∀ m, ∀ q' ∈ U, q' ∈ V ∩ V₁ → ∃ l, ∀ t, HX (M.Φ (s m q')).2 t =
      (r * N.kap (g2fsh (M.ϕ q')) t) • g2d_mul J₀ (conj (N.br (g2fsh (M.ϕ q')) l)) e₀ := by
    intro m q' h1 h2
    obtain ⟨v, hv, h3⟩ := hval m q' h2
    obtain ⟨l, hl⟩ := g3d_read_val hM N e₀ h1 hv
    refine ⟨l, fun t => ?_⟩
    rw [h3, g3d_read_smul M h1, map_smul, Pi.smul_apply, hl, smul_smul]
  have hzero : ∃ l, N.br (g2fsh (M.ϕ q)) l = 0 := by
    obtain ⟨m, hsq0⟩ := hex
    obtain ⟨l, hl⟩ := hread m q hq ⟨hqV, hqV₁⟩
    refine ⟨l, ?_⟩
    have h1 : (M.Φ (s m q)).2 = 0 := by
      have h2 := g3d_read_smul M hq 0 (g q)
      rw [zero_smul, zero_smul] at h2
      rw [hsq0, hq0]
      exact h2
    have h2 := hl 0
    rw [h1, map_zero] at h2
    have h3 := (smul_eq_zero.1 h2.symm).resolve_left (mul_ne_zero hr (N.kap_pos _).ne')
    exact (map_eq_zero (starRingEnd ℂ)).1 (g3d_mul_eq_zero hsq he₀ h3)
  obtain ⟨Vb, gb, hVb, hqb, hgc, hgp, hgd⟩ := g3d_br_deriv N hzero
  have hV2 : IsOpen (U ∩ (V ∩ V₁)) := M.isOpen_U.inter (hV.inter hV₁)
  let W₀ : Set UU := U' ∩ M.g ⁻¹' (U ∩ (V ∩ V₁))
  have hW₀ : IsOpen W₀ := M.base.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage M.isOpen_U' hV2
  let W : Set UU := W₀ ∩ {y | y.1.1 ∈ Vb}
  have hW : IsOpen W := hW₀.inter
    (hVb.preimage (continuous_fst.comp continuous_subtype_val))
  have hgx : M.g (M.ϕ q) = q := M.base.left_inv q hq
  have hxW : M.ϕ q ∈ W := by
    refine ⟨⟨M.base.mapsTo hq, ?_⟩, hqb⟩
    change M.g (M.ϕ q) ∈ U ∩ (V ∩ V₁)
    rw [hgx]
    exact ⟨hq, hqV, hqV₁⟩
  have hJ : ∀ x, J₀ (J₀ x) = -x := fun x => congrFun (congrArg DFunLike.coe hsq) x
  have hsec : EqOn (fun q => C.data.lift q (g q)) (M.Ψ ∘ SEC ∘ M.ϕ) U := hM.sec hg
  let c₀ := (g2b_chart u0 (XK) he).restrictInter hW
  have hsub : c₀.φ.source ⊆ U' := fun y hy => hy.2.1.1
  have hc₀ : (BB).IsChart c₀ := (g2b_chart_isChart u0 he).restrictInter hW
  have hxc : M.ϕ q ∈ c₀.φ.source := ⟨g2b_chart_mem u0 he, hxW⟩
  refine ⟨M.transportChart c₀ hsub, M.isChart_transportChart _ hsub hc₀, fun y hy => ?_,
    ⟨hq, hxc⟩, ?_⟩
  · have h1 : M.g (M.ϕ y) ∈ U ∩ (V ∩ V₁) := hy.2.2.1.2
    rw [M.base.left_inv y hy.1] at h1
    exact h1.2.1
  · intro m hsq0
    have hs' : (BB).IsScPlusSectionOn (M.Φ ∘ s m ∘ M.g) W :=
      (g3d_scPlus_iso M ((hs m).mono hV2 fun y hy => hy.2.1) hV2 inter_subset_left).mono hW
        inter_subset_left
    have h0' : (M.Φ ∘ s m ∘ M.g) (M.ϕ q) = SEC (M.ϕ q) := by
      change M.Φ (s m (M.g (M.ϕ q))) = _
      rw [hgx, hsq0]
      refine (congrArg M.Φ (hsec hq)).trans ?_
      exact M.zero.right_inv _ (M.base.mapsTo hq)
    have honto := g3d_onto (RK) (RX) hJ u0 he N hW hxW hs' (n := 24) (g := gb) hgc hgd he₀ hr
      (fun y hy => by
        obtain ⟨l, hl⟩ := hread m (M.g y) hy.1.2.1 hy.1.2.2
        rw [M.base.right_inv y hy.1.1] at hl
        obtain ⟨σ, hπ⟩ := hgp (g2fsh y) hy.2
        refine ⟨σ.symm l, fun t => ?_⟩
        have h1 := hπ (σ.symm l)
        rw [Equiv.apply_symm_apply] at h1
        rw [← show N.br (g2fsh y) l = gb (σ.symm l) y.1.1 from h1]
        exact hl t) hx h0' hE
    exact g3d_onto_iso M hsec (LocalBundle.isScSmoothSection_sec _ u0
      (g2b_sec_isScSmooth (RK) (RX) J₀)) hs' hc₀ hsub (fun y hy => hy.2) hxc
      (mem_iInter.1 ((LocalBundle.mem_smoothSet_iff _ u0).2 he) 1) honto

end Read

/-! ## 2. The periodic bump function -/

section Bump

variable (N : G3Num)

lemma g3d_Pb_kap (ζ : ℂ) : ∃ τ : G1ybSh, N.h₀ ≤ τ.1.re ∧ |ζ.re| < τ.1.re / 2 := by
  have h : 0 < N.h₀ + 2 * |ζ.re| + 1 := by have := N.h₀_pos; positivity
  refine ⟨⟨((N.h₀ + 2 * |ζ.re| + 1 : ℝ) : ℂ), by simpa using h⟩, ?_, ?_⟩
  · change N.h₀ ≤ ((N.h₀ + 2 * |ζ.re| + 1 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    have := abs_nonneg ζ.re
    linarith
  · change |ζ.re| < ((N.h₀ + 2 * |ζ.re| + 1 : ℝ) : ℂ).re / 2
    rw [Complex.ofReal_re]
    have := N.h₀_pos
    linarith

lemma g3d_Pb_nonneg (ζ : ℂ) : 0 ≤ g3b_Pb N ζ := by
  obtain ⟨τ, h1, h2⟩ := g3d_Pb_kap N ζ
  rw [← g3b_kap_pi N h1 h2.le]
  exact N.kap_nonneg _ _

lemma g3d_Pb_cont : Continuous (g3b_Pb N) := by
  refine continuous_iff_continuousAt.2 fun ζ => ?_
  obtain ⟨τ, h1, h2⟩ := g3d_Pb_kap N ζ
  have h3 : ContinuousAt (fun ζ => N.kap τ (g1yb_pi τ ζ)) ζ :=
    ((g3d_kap_cont N τ).comp (g1yb_continuous_pi τ)).continuousAt
  refine h3.congr ?_
  have h4 : ∀ᶠ ζ' : ℂ in 𝓝 ζ, |ζ'.re| < τ.1.re / 2 :=
    (Complex.continuous_re.abs.continuousAt).eventually_lt_const h2
  exact h4.mono fun ζ' h => g3b_kap_pi N h1 h.le

lemma g3d_Pb_zero_pos : 0 < g3b_Pb N 0 := by
  have h : g3b_Pb N 0 = N.bump 0 := by
    have h1 : (⟨(0 : ℂ).re, (0 : ℂ).im - round (0 : ℂ).im⟩ : ℂ) = 0 :=
      Complex.ext rfl (by simp)
    rw [g3b_Pb, h1, norm_zero]
  rw [h]
  exact g3b_bump_pos N

end Bump

/-! ## 3. The branches of the multisection -/

section Aux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : TorusLattice E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {δ : ℕ → ℝ} {hmono : StrictMono δ} (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (X : G2gAux E hδ0.le hmono) (N : G3Num) {e₀ : E}

local notation "CH" => g1yfCharts L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0)
  isCutoff_stdCutoff X.hc0 X.hc1 X.hsl
local notation "CF" => g2dFam L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0)
  isCutoff_stdCutoff X.hc0 X.hc1 X.hsl
local notation "GF" => g2dFamCR L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G
  X.hc0 X.hc1 X.hsl
local notation "BR" => g3Br L hsq hskew hδ0 hδ X N e₀
local notation "NA" => g1ydNa L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff

lemma g3d_CR (i : Option X.ι) : G2dCR ((CF) i) (torusJ L J₀ hsq) ((GF) i) :=
  g2dFamCR_CR L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1 X.hsl
    (fun _ => rfl) i

/-- **Over `a = 0` the form `∂̄_{J₀}` is not a multiple of a value of the multisection**, except
for the factor `0`. -/
theorem g3d_node_coef (he : e₀ ≠ 0) (z : G1ydNO L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff)
    (hz : NA z = 0) (l : Fin 24) (r : ℝ) (h : (GF) none z = r • (BR).val none z l) : r = 0 := by
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff z
  have hx : x.down.1.1 = 0 := (g1ydNa_mk L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff x).symm.trans hz
  let JJ : AlmostComplexStructure E E := g2aCst J₀ hsq
  let x₀ := g3bX0 JJ X.F (h0 := hδ0.le) (hmono := hmono) X.hS X.hF isCutoff_stdCutoff N e₀
  let f₀ : S2 → E := g1za_f JJ X.F X.hS X.hF (g3bSg N l • x₀)
  have hvals : f₀ ∈ gwIsoCmp_vals E := g2d_f_vals JJ X.F X.hS X.hF _
  refine g3d_node_zero_obj L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff x hx
    (κ := fun p => g3b_Pb N ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
    ((g3d_Pb_cont N).comp (by fun_prop)) (fun p => g3d_Pb_nonneg N _) (x₀ := (0, 0))
    (by simpa using g3d_Pb_zero_pos N) (by simp) (w := g3bSg N l • e₀)
    (smul_ne_zero (g3bSg_ne N l) he) (θ := gwIsoCmp_form JJ f₀) (fun p => ?_) r ?_
  · rw [gwIsoCmp_read_form JJ hvals]
    have h1 := g3bX0_read JJ X.F (h0 := hδ0.le) (hmono := hmono) X.hS X.hF isCutoff_stdCutoff N e₀
      ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
    have h2 : f₀ = g3bSg N l • g1za_f JJ X.F X.hS X.hF x₀ :=
      (g1za_fL JJ X.F X.hS X.hF).map_smul _ _
    rw [h2, Pi.smul_apply, smul_comm]
    exact congrArg (g3bSg N l • ·) h1
  · have h1 := (g3d_CR L hsq hskew hδ0 hδ X none).val
      (g1ydNP L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff x)
    rw [h] at h1
    refine h1.symm.trans ?_
    have hlt : ‖x.down.1.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
    refine (g2dNodeSg_mk L JJ X.S X.j X.hD X.F X.hS X.hF hδ0 isCutoff_stdCutoff x hlt _).trans ?_
    rw [g2dNs_zero JJ J₀ stdCutoff hlt hx]
    have h3 : ((r • (BR).val none (g1ydNP L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff x) l).1.down) =
        r • (g3bSg N l • x₀) :=
      congrArg (r • ·) (g3bNodeVec_zero JJ X.F X.hS X.hF isCutoff_stdCutoff N J₀ e₀ _ hz l)
    rw [h3]
    refine congrArg (Sigma.mk sphereNode) ?_
    have h4 : g1za_f JJ X.F X.hS X.hF (r • (g3bSg N l • x₀)) = r • f₀ :=
      (g1za_fL JJ X.F X.hS X.hF).map_smul _ _
    rw [h4]
    exact congrArg Subtype.val
      ((gwIsoCmp_readEquiv JJ).symm.map_smul r (⟨f₀, hvals⟩ : gwIsoCmp_vals E))

/-- **`∂̄_{J₀}` agrees with a real multiple of a value of the multisection only where both are
`0`**, for `e₀ ≠ 0`; the multiple is `0` if the domain has a node. -/
theorem g3d_eq_zero (he : e₀ ≠ 0) (i : Option X.ι) (q : ((CH) i).O) (l : Fin 24) (r : ℝ)
    (h : (GF) i q = r • (BR).val i q l) : (GF) i q = 0 ∧
      (r = 0 ∨ q ∈ g2fSm0 L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 hδ X.hc0 X.hc1 X.hsl i) := by
  by_cases hq : q ∈ g2fSm0 L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 hδ X.hc0 X.hc1 X.hsl i
  · refine ⟨?_, Or.inr hq⟩
    obtain ⟨U, U', M, hU, hM⟩ := g2fFam_rd L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF
      hδ0 hδ X.hc0 X.hc1 X.hsl i q hq
    exact g3d_read_zero hM (g3d_CR L hsq hskew hδ0 hδ X i) N he hU (v := (BR).val i q l)
      (fun τ u => let ⟨σ, hπ⟩ := g3Br_read L hsq hskew hδ0 hδ X N e₀ i q u; ⟨_, hπ l⟩) r h
  · cases i with
    | some i => exact absurd (mem_univ q) hq
    | none =>
      have h1 := g3d_node_coef L hsq hskew hδ0 hδ X N he q (not_not.1 hq) l r h
      exact ⟨by rw [h, h1, zero_smul], Or.inl h1⟩

/-- **Transversality of the branches `t β b`**: for `t ≠ 0`, `dim E = 2`, `e₀ ≠ 0` and a cut-off
function `β` equal to `1` near the constant maps, `∂̄_{J₀} - t β s_l` has a derivative onto the
fibre at every point where it is `0`. -/
theorem g3Br_transv [Nontrivial E] [Fact L.Cocompact] (k' : ℕ) (δ' : ℝ) (he : e₀ ≠ 0)
    (hE : finrank ℝ E = 2) {t : ℝ} (ht : t ≠ 0) {β : G3Fn (CH)}
    {U : Set (g3cZ (X.data L hsq hskew hδ0 hδ))}
    (hβ : G3Cut (X.data L hsq hskew hδ0 hδ) (X.dbar L hsq hskew hδ0 hδ k' δ').1.solutionSet U β) :
    G3cTransv ((BR).smul (β.scale t)) (X.val L hsq hskew hδ0 hδ) := by
  rintro i q - ⟨l, hl⟩
  obtain ⟨h0, h1⟩ := g3d_eq_zero L hsq hskew hδ0 hδ X N he i q l _ hl
  have hsol : g3cCl (X.data L hsq hskew hδ0 hδ) i q ∈
      (X.dbar L hsq hskew hδ0 hδ k' δ').1.solutionSet := by
    refine (G2gAux.solutionSet_eq L hsq hskew hδ0 hδ X k' δ').symm.subset ?_
    refine ⟨((CH) i).obj q, ?_, rfl⟩
    exact (g2e_hol_iff hδ0.le (((CH) i).obj q).2).1
      ((g2gVal_eq_zero_iff L _ hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0
        X.hc1 X.hsl (fun _ => rfl) i q).1 h0)
  have hβ1 := hβ.eventually_one hsol
  have hq : q ∈ g2fSm0 L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 hδ X.hc0 X.hc1 X.hsl i := by
    refine h1.resolve_left ?_
    change t * β.toFun i q ≠ 0
    rw [hβ1.self_of_nhds, mul_one]
    exact ht
  obtain ⟨U₀, U', M, hU, hM⟩ := g2fFam_rd L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF
    hδ0 hδ X.hc0 X.hc1 X.hsl i q hq
  obtain ⟨V₁, hV₁, hVo, hqV₁⟩ := eventually_nhds_iff.1 hβ1
  obtain ⟨V, s, hV, hqV, hs, hπ⟩ := ((BR).smul (β.scale t)).smooth i q
  obtain ⟨c, hc, hcV, hqc, h6⟩ :=
    g3d_onto_chart hsq hskew hM (g3d_CR L hsq hskew hδ0 hδ X i) N he hE hU h0 hV hqV hs hVo
      hqV₁ ht (fun m q' hq' => by
        obtain ⟨σ, h3⟩ := hπ q' hq'.1
        refine ⟨(BR).val i q' (σ m), fun τ u => ?_, ?_⟩
        · obtain ⟨σ', h4⟩ := g3Br_read L hsq hskew hδ0 hδ X N e₀ i q' u
          exact ⟨_, h4 (σ m)⟩
        · rw [h3 m]
          have h5 : (β.scale t).toFun i q' = t := by
            change t * β.toFun i q' = t
            rw [hV₁ q' hq'.2, mul_one]
          rw [G3Br.smul_val, h5]) (by
        obtain ⟨σ, h3⟩ := hπ q hqV
        refine ⟨σ.symm l, ?_⟩
        rw [h3, Equiv.apply_symm_apply]
        exact congrArg _ hl.symm)
  exact ⟨V, s, c, hV, hs, hπ, hc, hcV, hqc, h6⟩

end Aux

end GWMemoir
