import GWMemoir.G1YA3
import GWMemoir.GwIsoQGerm

/-!
# The torus chart, and the transition from the chart at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 61–70) and
Theorem 3.13 (compatibility of the uniformizers), at the self-node of `sphereNode`, for the
constant map into `Q = E`.

The node chart is the M-polyfold `O = {(a, v) : |a| < a₁, π_a v = v}` (`gwIsoLF_poly`), and
`(a, v)` stands for the glued map `⊕_a η_v` on `S_a`; for `a ≠ 0`, `S_a = ℂ / (iℤ + τ(a)ℤ)`.
Fix `a_*` with `0 < |a_*| < a₁` (for example `g1ya_ast`).  The torus chart is
`𝒯 = {(τ, w) : Re τ > 0, w ∈ K_{a_*}} ⊂ ℂ ⊕ H^{3,δ₀}_c`, and `(τ, w)` stands for the map
`⊕_{a_*} η_w` on `S¹ × S¹ = ℂ / (iℤ + τℤ)`, `ζ = x τ + i y` (`g1ya_pi`).

* `g1ya_torSplicing`, `g1ya_tor_isScRetract`, **`g1ya_torPoly`**: `𝒯` is an M-polyfold, the core
  of the splicing with the constant projection `π_{a_*}` over `Re τ > 0`.
* `g1ya_tau a₀ a`: the branch of `τ(a)` near `a₀`, smooth also across the negative real axis;
  `g1ya_tau_eq`: it is `τ(a) + m i` with an integer `m`.
* `g1ya_fwA`, **`g1ya_fwA_scSmooth`**: `(a, v) ↦ (τ(a), w(a, v))` is sc-smooth on
  `W_{a₀} ⊕ H^{3,δ₀}_c`; `g1ya_bwA`, **`g1ya_bwA_scSmooth`**: the reverse map.
* **`g1ya_fwA_lift`**: `⊕_{a_*} η_{w(a, v)} ∘ π_{τ(a)} = ⊕_a η_v ∘ π_a` on `ℂ`: the identity of
  `ℂ` covers an isomorphism of the two stable maps; `g1ya_fwA_shear`: the same on `S¹ × S¹`,
  with the matrix `(1, 0; -m, 1)`.
* **`g1ya_trans_isScDiffeoOn`**: the transition is an sc-diffeomorphism from
  `{(a, v) ∈ O : a ∈ W_{a₀}}` onto `{(τ, w) ∈ 𝒯 : τ - τ(a₀) ∈ Σ_{a₀}}`.
* **`g1ya_trans_exists`**: for every `(a₀, v₀) ∈ O` with `a₀ ≠ 0`, with no other condition on
  `v₀`: a local sc-diffeomorphism from the node chart to the torus chart defined near
  `(a₀, v₀)`, over isomorphisms of stable maps.
* `g1ya_witness`: an atlas, weights and a neck with all the hypotheses.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The covering `ℂ → S¹ × S¹` with the lattice `iℤ + τℤ`, and the branch of `τ(a)` -/

section Tau

/-- **The covering `ζ = x τ + i y ↦ ([x], [y])`** of `S¹ × S¹` by `ℂ`, with the lattice
`iℤ + τℤ`. -/
def g1ya_pi (τ ζ : ℂ) : G1yaT := g1ya_mk (ζ.re / τ.re, ζ.im - τ.im * (ζ.re / τ.re))

/-- The shape `τ(a) = R(a) + 2 + i ϑ(a)` of `S_a`. -/
def g1ya_shape (a : ℂ) : ℂ := ⟨(gwIsoT_P a).L, (gwIsoT_P a).ϑ⟩

lemma g1ya_pi_shape (a ζ : ℂ) : g1ya_pi (g1ya_shape a) ζ = gwIsoT_pi (gwIsoT_P a) ζ := rfl

/-- **The branch of `τ(a)` near `a₀`**. -/
def g1ya_tau (a₀ a : ℂ) : ℂ := g1ya_shape a₀ + gwIsoPa_shape a₀ a

lemma g1ya_tau_self (a₀ : ℂ) : g1ya_tau a₀ a₀ = g1ya_shape a₀ := by
  rw [g1ya_tau, gwIsoPa_shape_self, add_zero]

variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)

include ha0 ha in
lemma g1ya_shape_re_pos : 0 < (g1ya_shape a₀).re := gwIsoT_L_pos _

include ha0 ha in
lemma g1ya_tau_re {a : ℂ} (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2) :
    (g1ya_tau a₀ a).re = (gwIsoT_P a).L := by
  rw [g1ya_tau, Complex.add_re, gwIsoPa_shape_re, gwIsoT_P_L h0 h]
  change (gwIsoT_P a₀).L + _ = _
  rw [gwIsoT_P_L ha0 ha]
  ring

include ha0 ha in
/-- **The branch differs from `τ(a)` by an integer multiple of `i`.** -/
lemma g1ya_tau_eq {a : ℂ} (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2) :
    ∃ m : ℤ, g1ya_tau a₀ a = g1ya_shape a + (m : ℂ) * Complex.I := by
  obtain ⟨n, hn⟩ := gwIsoPa_theta_int ha0 h0
  obtain ⟨n₀, hn₀⟩ := gwIsoPa_theta_int ha0 ha0
  refine ⟨n₀ - n, Complex.ext ?_ ?_⟩
  · rw [g1ya_tau_re ha0 ha h0 h]
    simp [g1ya_shape]
  · have e1 : (g1ya_shape a₀).im = glTwist a₀ := rfl
    have e2 : (g1ya_shape a).im = glTwist a := rfl
    have e3 : ((((n₀ - n : ℤ) : ℂ)) * Complex.I).im = (n₀ - n : ℝ) := by simp
    rw [g1ya_tau, Complex.add_im, Complex.add_im, gwIsoPa_shape_im, e1, e2, e3, hn, hn₀]
    ring

/-- A matrix `(1, 0; -m, 1)`. -/
def g1ya_shear (m : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; -m, 1], by simp [Matrix.det_fin_two]⟩

/-- **The change of the shape by `m i`** is the matrix `(1, 0; -m, 1)` on `S¹ × S¹`. -/
lemma g1ya_shear_pi (m : ℤ) (τ ζ : ℂ) :
    g1ya_sl (g1ya_shear m) (g1ya_pi τ ζ) = g1ya_pi (τ + (m : ℂ) * Complex.I) ζ := by
  rw [g1ya_pi, g1ya_sl_mk, g1ya_pi]
  refine congrArg g1ya_mk (Prod.ext ?_ ?_)
  · simp [g1ya_slR, g1ya_shear]
  · simp [g1ya_slR, g1ya_shear]
    ring

end Tau

/-! ## 2. The torus chart -/

section Torus

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ} (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD

/-- **A reference value** `a_* = a₁/2`. -/
def g1ya_ast : ℂ := ((gwIsoKP_a1 A hF / 2 : ℝ) : ℂ)

lemma g1ya_ast_ne : g1ya_ast hF ≠ 0 := by
  have := gwIsoKP_a1_pos hF
  rw [g1ya_ast, Ne, Complex.ofReal_eq_zero]
  positivity

lemma g1ya_ast_lt : ‖g1ya_ast hF‖ < gwIsoKP_a1 A hF := by
  have := gwIsoKP_a1_pos hF
  rw [g1ya_ast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith

/-- The shapes `Re τ > 0`. -/
def g1ya_half : Set ((ScBanach.const ℂ) 0) := {τ : ℂ | 0 < τ.re}

lemma g1ya_isOpen_half : IsOpen (g1ya_half : Set ℂ) :=
  isOpen_lt continuous_const Complex.continuous_re

include hδ0 hc1 in
/-- `(τ, w) ↦ π_{a_*} w` is sc-smooth on `{Re τ > 0} ⊕ H^{3,δ₀}_c`. -/
theorem g1ya_tor_proj_isScSmooth :
    IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := SE) (famDom SE g1ya_half)
      fun p => gwIsoLS_proj S j hβ hF hD c p.2 := by
  have hU : IsScDomain (linFamDom SE) (famDom SE g1ya_half) := isScDomain_famDom g1ya_isOpen_half
  have hV : IsScDomain (linFamDom SE) (linFamU SE (gwIsoKP_a1 A hF)) := isScDomain_linFamU
  have hpi := gwIsoLS_proj_isScSmooth S j hβ hF hD hδ0
  have hc : IsScSmooth (famDom SE g1ya_half) fun _ : (linFamDom SE) 0 =>
      (c : (ScBanach.const ℂ) 0) :=
    IsScSmooth.of_contDiffOn_finiteDimensional hU contDiffOn_const
  have hsnd : IsScSmooth (famDom SE g1ya_half) fun p : (linFamDom SE) 0 => p.2 :=
    ((ScBanach.const ℂ).prodSndOp SE).isScSmooth hU
  have hpair := hc.scPair hU hsnd
  have hcomp := IsScSmooth.comp hU hV hpi hpair fun _ _ =>
    show ‖c‖ < gwIsoKP_a1 A hF from hc1
  exact hcomp

/-- **The splicing of the torus chart**: over `Re τ > 0` the constant projection `π_{a_*}`. -/
def g1ya_torSplicing : ScSplicing (ScBanach.const ℂ) SE univ where
  V := g1ya_half
  proj _ := gwIsoLS_proj S j hβ hF hD c
  relOpen := ⟨isPartialQuadrant_univ _, g1ya_half, g1ya_isOpen_half, (inter_univ _).symm⟩
  idem _ _ := gwIsoLS_proj_idem S j hβ hF hD hc1
  isScSmooth := by
    have e : (g1ya_half ×ˢ (univ : Set (SE 0))) = famDom SE g1ya_half := by
      ext p; simp [famDom]
    rw [e]
    exact g1ya_tor_proj_isScSmooth S j hD hF hδ0 hβ hc1

local notation "KT" => ScSplicing.core (g1ya_torSplicing S j hD hF hδ0 hβ hc1)

theorem g1ya_tor_isScRetract :
    IsScRetract ((ScBanach.const ℂ).prod SE) (univ ×ˢ univ) KT :=
  (g1ya_torSplicing S j hD hF hδ0 hβ hc1).isScRetract_core

/-- **The points of the torus chart**: `(τ, w)` with `Re τ > 0` and `w ∈ K_{a_*}`. -/
lemma g1ya_tor_mem_iff (τ : ℂ) (w : SE 0) :
    ((τ, w) : (ScBanach.const ℂ) 0 × SE 0) ∈ KT ↔
      0 < τ.re ∧ gwIsoLS_proj S j hβ hF hD c w = w := Iff.rfl

/-- The point `(1, 0)`. -/
def g1ya_tor_o0 : KT :=
  ⟨((1 : ℂ), 0), by
    change 0 < (1 : ℂ).re ∧ gwIsoLS_proj S j hβ hF hD c 0 = 0
    exact ⟨by simp, map_zero _⟩⟩

/-- The space of the torus chart. -/
abbrev g1ya_torO : Type 1 := ULift.{1} KT

/-- **The torus chart `𝒯 = {Re τ > 0} × K_{a_*}` as an M-polyfold.** -/
abbrev g1ya_torPoly : MPolyfold (g1ya_torO S j hD hF hδ0 hβ hc1) :=
  saUPolyR (g1ya_tor_isScRetract S j hD hF hδ0 hβ hc1) (g1ya_tor_o0 S j hD hF hδ0 hβ hc1)

end Torus

/-! ## 3. The transition maps of the ambient spaces -/

section Amb

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "WW" => gwIsoPb_w S j hD hF hβ ha0 ha1
local notation "UP" => g1ya_op S j hD hS hF hδ0 hβ ha0 ha1 hc0 hc1 g1ya_loc_id
local notation "DN" => g1ya_op S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 g1ya_loc_id
local notation "SIG" => gwIsoQG_Sig a₀ (gwIsoKP_a1 A hF)

/-- **The transition map `(a, v) ↦ (τ(a), w(a, v))`** of the ambient spaces,
`w(a, v) = (⊕_{a_*})⁻¹ ⊕_{a₀} (w_{a₀}(a, v))`. -/
def g1ya_fwA (p : ℂ × SE 0) : ℂ × SE 0 := (g1ya_tau a₀ p.1, UP 0 (WW p))

/-- **The reverse map** `(τ, w) ↦ (b(σ), Q_{b(σ)} ((⊕_{a₀})⁻¹ ⊕_{a_*} w))`, `σ = τ - τ(a₀)`. -/
def g1ya_bwA (p : ℂ × SE 0) : ℂ × SE 0 :=
  gwIsoQG_Gt hD hS hF hβ ha0 ha1 (p.1 - g1ya_shape a₀, DN 0 p.2)

/-- **`(a, v) ↦ (τ(a), w(a, v))` is sc-smooth** on `W_{a₀} ⊕ H^{3,δ₀}_c`. -/
theorem g1ya_fwA_scSmooth :
    IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := (ScBanach.const ℂ).prod SE)
      (famDom SE (gwIsoPa_W a₀)) (g1ya_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1) := by
  have hU := isScDomain_famDom (X := SE) (gwIsoPa_isOpen_W a₀)
  have h1 : IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := ScBanach.const ℂ)
      (famDom SE (gwIsoPa_W a₀)) (fun p => g1ya_tau a₀ p.1) := by
    refine IsScSmooth.of_contDiffOn_finiteDimensional hU ?_
    exact contDiffOn_const.add ((gwIsoPa_shape_contDiffOn a₀).comp contDiff_fst.contDiffOn
      fun p hp => hp.1)
  have h2 := IsScSmooth.comp hU (isScDomain_univ SE) ((UP).isScSmooth (isScDomain_univ SE))
    (gwIsoQW_w_scSmooth S j hD hS hF hδ0 hβ ha0 ha1) fun _ _ => mem_univ _
  exact h1.scPair hU h2

/-- The shapes of the image, `τ - τ(a₀) ∈ Σ_{a₀}`. -/
def g1ya_imT (a₀ : ℂ) (r : ℝ) : Set ℂ := {τ | τ - g1ya_shape a₀ ∈ gwIsoQG_Sig a₀ r}

include ha0 ha1 in
lemma g1ya_isOpen_imT : IsOpen (g1ya_imT a₀ (gwIsoKP_a1 A hF)) :=
  (gwIsoQG_isOpen_Sig (ha0 := ha0) (ha1 := ha1)).preimage (continuous_id.sub continuous_const)

/-- **The reverse map is sc-smooth** on `{τ - τ(a₀) ∈ Σ_{a₀}} ⊕ H^{3,δ₀}_c`. -/
theorem g1ya_bwA_scSmooth :
    IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := (ScBanach.const ℂ).prod SE)
      (famDom SE (g1ya_imT a₀ (gwIsoKP_a1 A hF)))
      (g1ya_bwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1) := by
  have hU := isScDomain_famDom (X := SE) (g1ya_isOpen_imT (hF := hF) ha0 ha1)
  have h1 : IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := ScBanach.const ℂ)
      (famDom SE (g1ya_imT a₀ (gwIsoKP_a1 A hF)))
      (fun p => ((p.1 : ℂ) - g1ya_shape a₀ : ℂ)) :=
    IsScSmooth.of_contDiffOn_finiteDimensional hU
      (contDiff_fst.contDiffOn.sub contDiffOn_const)
  have h2 := IsScSmooth.comp hU (isScDomain_univ SE) ((DN).isScSmooth (isScDomain_univ SE))
    (((ScBanach.const ℂ).prodSndOp SE).isScSmooth hU) fun _ _ => mem_univ _
  exact IsScSmooth.comp hU
    (isScDomain_famDom (X := SE) (gwIsoQG_isOpen_Sig (ha0 := ha0) (ha1 := ha1)))
    (gwIsoQG_Gt_scSmooth hD hS hF hβ ha0 ha1) (h1.scPair hU h2) fun p hp => hp

/-- **The transition is covered by the identity of `ℂ`**: for `a ∈ W_{a₀}` and every `v`,
`⊕_{a_*} η_{w(a, v)} (π_{τ(a)} ζ) = ⊕_a η_v (π_a ζ)`. -/
theorem g1ya_fwA_lift {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v : SE 0) (ζ : ℂ) :
    g1ya_G hD β hc0 (gwIsoKP_a1_half hF hc1)
        (g1ya_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 (a, v)).2 (g1ya_pi (g1ya_tau a₀ a) ζ) =
      g1ya_G hD β (gwIsoPa_W_ne hW) hW.2.1 v (g1ya_pi (g1ya_shape a) ζ) := by
  have ha := gwIsoKP_a1_half hF ha1
  have hne := gwIsoPa_W_ne hW
  set x : gwIsoT_Sa a := (g1ya_e hne hW.2.1).symm (gwIsoT_pi (gwIsoT_P a) ζ)
  have hx : gwIsoT_e hne hW.2.1 x = gwIsoT_pi (gwIsoT_P a) ζ := Equiv.apply_symm_apply _ _
  have e1 := congrFun (g1ya_op_G S j hD hS hF hδ0 hβ ha0 ha1 hc0 hc1 g1ya_loc_id (WW (a, v)))
    (g1ya_pi (g1ya_tau a₀ a) ζ)
  refine e1.trans ?_
  have h2 := gwIsoPa_isoShape_pi ha0 ha hne hW.2.1 x hx
  have hL : (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)).L = (g1ya_tau a₀ a).re := by
    rw [gwIsoO_P_L ha0 ha hW.2.2, g1ya_tau, Complex.add_re]
    change _ = (gwIsoT_P a₀).L + _
    rw [gwIsoT_P_L ha0 ha]
  have hθ : (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)).ϑ = (g1ya_tau a₀ a).im := rfl
  have h3 : (gwIsoT_pi (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)) ζ : G1yaT) =
      g1ya_pi (g1ya_tau a₀ a) ζ := by
    rw [g1ya_pi, ← hL, ← hθ]
    rfl
  have h4 : g1ya_e ha0 ha ((gwIsoPa_isoShape ha0 ha hne hW.2.1).φ x) =
      g1ya_pi (g1ya_tau a₀ a) ζ := h2.trans h3
  have h5 := ((gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW v _).1 rfl).2 x
  change g1ya_G hD β ha0 _ (WW (a, v)) (g1ya_pi (g1ya_tau a₀ a) ζ) = _
  rw [← h4]
  exact (g1ya_G_e hD ha0 ha (WW (a, v)) _).trans h5

/-- **The same on `S¹ × S¹`**: with `τ(a) + m i` the branch of `τ` near `a₀`, the matrix
`(1, 0; -m, 1)` carries `⊕_a η_v` to `⊕_{a_*} η_{w(a, v)}`. -/
theorem g1ya_fwA_shear {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) :
    ∃ m : ℤ, g1ya_tau a₀ a = g1ya_shape a + (m : ℂ) * Complex.I ∧ ∀ (v : SE 0) (t : G1yaT),
      g1ya_G hD β hc0 (gwIsoKP_a1_half hF hc1)
          (g1ya_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 (a, v)).2 (g1ya_sl (g1ya_shear m) t) =
        g1ya_G hD β (gwIsoPa_W_ne hW) hW.2.1 v t := by
  obtain ⟨m, hm⟩ := g1ya_tau_eq ha0 (gwIsoKP_a1_half hF ha1) (gwIsoPa_W_ne hW) hW.2.1
  refine ⟨m, hm, fun v t => ?_⟩
  obtain ⟨ζ, rfl⟩ : ∃ ζ, g1ya_pi (g1ya_shape a) ζ = t := gwIsoT_pi_surjective (gwIsoT_P a) t
  rw [g1ya_shear_pi, ← hm]
  exact g1ya_fwA_lift S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hW v ζ

end Amb

/-! ## 4. The local sc-diffeomorphism between the two M-polyfolds -/

section Trans

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "WW" => gwIsoPb_w S j hD hF hβ ha0 ha1
local notation "KN" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)
local notation "KT" => ScSplicing.core (g1ya_torSplicing S j hD hF hδ0 hβ hc1)
local notation "ON" => gwIsoLF_O S j hD hF hδ0 hβ
local notation "OT" => g1ya_torO S j hD hF hδ0 hβ hc1
local notation "FA" => g1ya_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1
local notation "BA" => g1ya_bwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1

/-- The open set `{(a, v) : a ∈ W_{a₀}}` of the node chart. -/
def g1ya_dom (a₀ : ℂ) : Set ON := {q | q.down.1.1 ∈ gwIsoPa_W a₀}

/-- The open set `{(τ, w) : τ - τ(a₀) ∈ Σ_{a₀}}` of the torus chart. -/
def g1ya_img (a₀ : ℂ) : Set OT := {q | q.down.1.1 ∈ g1ya_imT a₀ (gwIsoKP_a1 A hF)}

lemma g1ya_isOpen_dom (a₀ : ℂ) : IsOpen (g1ya_dom S j hD hF hδ0 hβ a₀) :=
  (gwIsoPa_isOpen_W a₀).preimage
    (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))

include ha0 ha1 in
lemma g1ya_isOpen_img : IsOpen (g1ya_img S j hD hF hδ0 hβ hc1 a₀) :=
  (g1ya_isOpen_imT (hF := hF) ha0 ha1).preimage
    (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))

lemma g1ya_fwA_mem {p : ℂ × SE 0} (hp : p.1 ∈ gwIsoPa_W a₀) : FA p ∈ KT := by
  refine ⟨?_, g1ya_op_proj S j hD hS hF hδ0 hβ ha0 ha1 hc0 hc1 g1ya_loc_id _⟩
  change 0 < (g1ya_tau a₀ p.1).re
  rw [g1ya_tau_re ha0 (gwIsoKP_a1_half hF ha1) (gwIsoPa_W_ne hp) hp.2.1]
  exact gwIsoT_L_pos _

/-- On the core the reverse map inverts the transition. -/
lemma g1ya_bwA_fwA {p : ℂ × SE 0} (hp : p.1 ∈ gwIsoPa_W a₀) (hK : p ∈ KN) : BA (FA p) = p := by
  have h1 : g1ya_tau a₀ p.1 - g1ya_shape a₀ = gwIsoPa_shape a₀ p.1 := add_sub_cancel_left _ _
  have h2 : g1ya_op S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 g1ya_loc_id 0
      (g1ya_op S j hD hS hF hδ0 hβ ha0 ha1 hc0 hc1 g1ya_loc_id 0 (WW p)) = WW p :=
    (g1ya_op_op S j hD hS hF hδ0 hβ ha0 ha1 hc0 hc1 ha0 ha1 g1ya_loc_id g1ya_loc_id _).trans
      (g1ya_op_id_of_mem S j hD hS hF hδ0 hβ ha0 ha1 _ (fun _ => rfl)
        (gwIsoMix_w_mem S j hD hS hF hδ0 hβ ha0 ha1 hp p.2))
  change gwIsoQG_Gt hD hS hF hβ ha0 ha1 (g1ya_tau a₀ p.1 - g1ya_shape a₀,
    g1ya_op S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 g1ya_loc_id 0
      (g1ya_op S j hD hS hF hδ0 hβ ha0 ha1 hc0 hc1 g1ya_loc_id 0 (WW p))) = p
  rw [h1, h2]
  change (gwIsoQG_b a₀ (gwIsoPa_shape a₀ p.1),
    gwIsoQRS_rev hD hS hF hβ ha0 ha1 (gwIsoQG_b a₀ (gwIsoPa_shape a₀ p.1), WW p)) = p
  rw [gwIsoQG_b_shape ha0]
  exact Prod.ext rfl (gwIsoQRS_rev_w S j hD hS hF hδ0 hβ ha0 ha1 hp hK)

/-- On the torus chart, the reverse map takes values in the core over `W_{a₀}`, and the
transition inverts it. -/
lemma g1ya_bwA_spec {p : ℂ × SE 0} (hp : p.1 ∈ g1ya_imT a₀ (gwIsoKP_a1 A hF)) (hK : p ∈ KT) :
    BA p ∈ KN ∧ (BA p).1 ∈ gwIsoPa_W a₀ ∧ FA (BA p) = p := by
  obtain ⟨hσ, hbW, hb1⟩ := hp
  set σ := p.1 - g1ya_shape a₀
  set u := g1ya_op S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 g1ya_loc_id 0 p.2
  obtain ⟨v, hvK, hvw⟩ := gwIsoQG_w_surj S j hD hS hF hδ0 hβ ha0 ha1 hbW hb1
    (g1ya_op_proj S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 g1ya_loc_id p.2)
  have e : BA p = (gwIsoQG_b a₀ σ, v) := by
    have h1 : gwIsoQRS_rev hD hS hF hβ ha0 ha1 (gwIsoQG_b a₀ σ, u) = v := by
      have h2 : u = WW (gwIsoQG_b a₀ σ, v) := hvw.symm
      rw [h2]
      exact gwIsoQRS_rev_w S j hD hS hF hδ0 hβ ha0 ha1 hbW hvK
    exact Prod.ext rfl h1
  rw [e]
  refine ⟨hvK, hbW, ?_⟩
  change (g1ya_shape a₀ + gwIsoPa_shape a₀ (gwIsoQG_b a₀ σ),
    g1ya_op S j hD hS hF hδ0 hβ ha0 ha1 hc0 hc1 g1ya_loc_id 0 (WW (gwIsoQG_b a₀ σ, v))) = p
  rw [gwIsoQG_shape_b ha0 (gwIsoKP_a1_half hF ha1) hσ, hvw]
  refine Prod.ext (add_sub_cancel _ _) ?_
  exact (g1ya_op_op S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hc0 hc1 g1ya_loc_id g1ya_loc_id _).trans
    (g1ya_op_id_of_mem S j hD hS hF hδ0 hβ hc0 hc1 _ (fun _ => rfl) hK.2)

/-- **The transition map** from the node chart to the torus chart. -/
def g1ya_T (q : ON) : OT := by
  classical
  exact ULift.up (if h : FA q.down.1 ∈ KT then ⟨_, h⟩ else g1ya_tor_o0 S j hD hF hδ0 hβ hc1)

/-- **The reverse transition map** from the torus chart to the node chart. -/
def g1ya_B (q : OT) : ON := by
  classical
  exact ULift.up (if h : BA q.down.1 ∈ KN then ⟨_, h⟩ else gwIsoLF_o0 S j hD hF hδ0 hβ)

lemma g1ya_T_down {q : ON} (hq : q ∈ g1ya_dom S j hD hF hδ0 hβ a₀) :
    (g1ya_T S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 q).down.1 = FA q.down.1 := by
  unfold g1ya_T
  classical
  exact gwIsoQG_dite_val _ (g1ya_fwA_mem S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hq)

lemma g1ya_B_down {q : OT} (hq : q ∈ g1ya_img S j hD hF hδ0 hβ hc1 a₀) :
    (g1ya_B S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 q).down.1 = BA q.down.1 := by
  unfold g1ya_B
  classical
  exact gwIsoQG_dite_val _ (g1ya_bwA_spec S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hq q.down.2).1

/-- **The transition from the node chart to the torus chart is an sc-diffeomorphism** from
`{(a, v) : a ∈ W_{a₀}}` onto `{(τ, w) : τ - τ(a₀) ∈ Σ_{a₀}}`. -/
theorem g1ya_trans_isScDiffeoOn :
    (gwIsoLF_poly S j hD hF hδ0 hβ).IsScDiffeoOn (g1ya_torPoly S j hD hF hδ0 hβ hc1)
      (g1ya_T S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1) (g1ya_B S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1)
      (g1ya_dom S j hD hF hδ0 hβ a₀) (g1ya_img S j hD hF hδ0 hβ hc1 a₀) := by
  have hT := fun q hq => g1ya_T_down S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 (q := q) hq
  have hB := fun q hq => g1ya_B_down S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 (q := q) hq
  have mT : ∀ q ∈ g1ya_dom S j hD hF hδ0 hβ a₀,
      g1ya_T S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 q ∈ g1ya_img S j hD hF hδ0 hβ hc1 a₀ := by
    intro q hq
    change (g1ya_T S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 q).down.1.1 - g1ya_shape a₀ ∈
      gwIsoQG_Sig a₀ (gwIsoKP_a1 A hF)
    rw [hT q hq]
    have h1 : g1ya_tau a₀ q.down.1.1 - g1ya_shape a₀ = gwIsoPa_shape a₀ q.down.1.1 :=
      add_sub_cancel_left _ _
    change g1ya_tau a₀ q.down.1.1 - g1ya_shape a₀ ∈ _
    rw [h1]
    have e := gwIsoQG_b_shape ha0 q.down.1.1
    refine ⟨hq.2.2, ?_, ?_⟩
    · rw [e]
      exact hq
    · rw [e]
      exact ((gwIsoLS_core_iff S j hβ hF hD hδ0 _ _).1 q.down.2).1
  have mB : ∀ q ∈ g1ya_img S j hD hF hδ0 hβ hc1 a₀,
      g1ya_B S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 q ∈ g1ya_dom S j hD hF hδ0 hβ a₀ := by
    intro q hq
    change (g1ya_B S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 q).down.1.1 ∈ gwIsoPa_W a₀
    rw [hB q hq]
    exact (g1ya_bwA_spec S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hq q.down.2).2.1
  refine ⟨?_, ?_, mT, mB, fun q hq => ?_, fun q hq => ?_⟩
  · exact saC_isScSmoothOn_retract _ _ _ _ (g1ya_isOpen_dom S j hD hF hδ0 hβ a₀)
      (isScDomain_famDom (gwIsoPa_isOpen_W a₀))
      (g1ya_fwA_scSmooth S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1) (fun _ hx => hx) hT
  · exact saC_isScSmoothOn_retract _ _ _ _ (g1ya_isOpen_img S j hD hF hδ0 hβ hc1 ha0 ha1)
      (isScDomain_famDom (g1ya_isOpen_imT (hF := hF) ha0 ha1))
      (g1ya_bwA_scSmooth S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1) (fun _ hx => hx) hB
  · refine ULift.ext _ _ (Subtype.ext ?_)
    rw [hB _ (mT q hq), hT q hq]
    exact g1ya_bwA_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hq q.down.2
  · refine ULift.ext _ _ (Subtype.ext ?_)
    rw [hT _ (mB q hq), hB q hq]
    exact (g1ya_bwA_spec S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hq q.down.2).2.2

include hS hc0 in
/-- **The transition node chart → torus chart at an arbitrary point `(a₀, v₀)`, `a₀ ≠ 0`.**
There are an open neighbourhood `U` of `(a₀, v₀)` in the node chart, an open set `V` of the torus
chart and an sc-diffeomorphism `T : U → V`, `T(a, v) = (τ, w)`, with
`⊕_{a_*} η_w ∘ π_τ = ⊕_a η_v ∘ π_a` on `ℂ`, where `τ = τ(a) + m i` with an integer `m`; at `a₀`,
`τ = τ(a₀)`. -/
theorem g1ya_trans_exists (q₀ : ON) (h : q₀.down.1.1 ≠ 0) :
    ∃ (U : Set ON) (V : Set OT) (T : ON → OT) (B : OT → ON),
      IsOpen U ∧ IsOpen V ∧ q₀ ∈ U ∧
      (gwIsoLF_poly S j hD hF hδ0 hβ).IsScDiffeoOn (g1ya_torPoly S j hD hF hδ0 hβ hc1) T B U V ∧
      (T q₀).down.1.1 = g1ya_shape q₀.down.1.1 ∧
      ∀ q ∈ U, ∃ (hq0 : q.down.1.1 ≠ 0) (hq1 : ‖q.down.1.1‖ < 1 / 2),
        (∃ m : ℤ, (T q).down.1.1 = g1ya_shape q.down.1.1 + (m : ℂ) * Complex.I) ∧
        ∀ ζ : ℂ, g1ya_G hD β hc0 (gwIsoKP_a1_half hF hc1) (T q).down.1.2
            (g1ya_pi (T q).down.1.1 ζ) =
          g1ya_G hD β hq0 hq1 q.down.1.2 (g1ya_pi (g1ya_shape q.down.1.1) ζ) := by
  have h1 : ‖q₀.down.1.1‖ < gwIsoKP_a1 A hF :=
    ((gwIsoLS_core_iff S j hβ hF hD hδ0 _ _).1 q₀.down.2).1
  have h2 := gwIsoKP_a1_half hF h1
  have hmem : q₀ ∈ g1ya_dom S j hD hF hδ0 hβ q₀.down.1.1 := gwIsoPa_mem_W h h2
  refine ⟨_, _, _, _, g1ya_isOpen_dom S j hD hF hδ0 hβ q₀.down.1.1,
    g1ya_isOpen_img S j hD hF hδ0 hβ hc1 h h1, hmem,
    g1ya_trans_isScDiffeoOn S j hD hS hF hδ0 hβ hc0 hc1 h h1, ?_, fun q hq => ?_⟩
  · rw [g1ya_T_down S j hD hS hF hδ0 hβ hc0 hc1 h h1 hmem]
    exact g1ya_tau_self _
  · refine ⟨gwIsoPa_W_ne hq, hq.2.1, ?_, fun ζ => ?_⟩
    · rw [g1ya_T_down S j hD hS hF hδ0 hβ hc0 hc1 h h1 hq]
      exact g1ya_tau_eq h h2 (gwIsoPa_W_ne hq) hq.2.1
    · rw [g1ya_T_down S j hD hS hF hδ0 hβ hc0 hc1 h h1 hq]
      exact g1ya_fwA_lift S j hD hS hF hδ0 hβ hc0 hc1 h h1 hq q.down.1.2 ζ

end Trans

/-! ## 5. A witness -/

/-- **A witness for the hypotheses**: for every finite-dimensional `E` there are a symmetric
standard atlas along the constant map, weights, a neck, a cut-off function and a reference value
`a_*` with all the hypotheses of this file. -/
theorem g1ya_witness (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (_ : gwIso_Sym A)
      (_ : Fin A.nn) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
      (_ : SectionsDense A δ h0 hmono) (_ : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (β : ℝ → ℝ)
      (c : ℂ), 0 < δ 0 ∧ IsCutoff β ∧ c ≠ 0 ∧ ‖c‖ < gwIsoKP_a1 A hF := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  exact ⟨A, S, j, nodeWeights, nodeWeights_spec.1.le, nodeWeights_spec.2.1,
    gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS, hS, hF,
    _, g1ya_ast hF, nodeWeights_spec.1, isCutoff_stdCutoff, g1ya_ast_ne hF, g1ya_ast_lt hF⟩

end GWMemoir
