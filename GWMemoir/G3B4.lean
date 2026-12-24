import GWMemoir.G3B3

/-!
# The vectors of the multisection in the space of forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (p. 96), at the self-node
of `sphereNode`.  Data: the scalar data `N` of `GWMemoir.G3A0`, `J₀² = -1` on `E` and `e₀ ∈ E`.

* `g3bVec c τ y`: the vector of `X_c` with `H_c = kap_τ y`.
* `g3bTorVec c τ₁ τ l`: the vector over the shape `τ` in a torus chart at `τ₁`, with
  `H_c = kap_τ \bar ν \bar{br(τ, l)} e₀`, `ν = τ + \bar τ₁`.
* `g3bNodeVec a l`: the vector over the gluing parameter `a`: for `a ≠ 0` the one with
  `H_a = kap_{τ(a)} \bar{br(τ(a), l)} e₀`; for `a = 0` the vector `±ε x₀`, `x₀` the fixed vector.
* **`g3b_tor_lift`**, **`g3b_node_lift_ne`**, **`g3b_node_lift_zero`**: near every parameter these
  24 vectors are, up to the order, the values of sc-smooth maps into `X¹`; near `a = 0` the maps are
  constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

section Mul

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `t ↦ z(t) · y(t)` is smooth. -/
lemma g3b_mul_smooth (J₀ : E →L[ℝ] E) {V : Set ℂ} {z : ℂ → ℂ} {y : ℂ → E}
    (hz : ContDiffOn ℝ ∞ z V) (hy : ContDiffOn ℝ ∞ y V) :
    ContDiffOn ℝ ∞ (fun t => g2d_mul J₀ (conj (z t)) (y t)) V := by
  have h1 : ContDiffOn ℝ ∞ (fun t => conj (z t)) V := Complex.conjCLE.contDiff.comp_contDiffOn hz
  have h2 : ContDiffOn ℝ ∞ (fun t => J₀ (y t)) V := J₀.contDiff.comp_contDiffOn hy
  exact (((Complex.reCLM.contDiff.comp_contDiffOn h1).smul hy).add
    ((Complex.imCLM.contDiff.comp_contDiffOn h1).smul h2)).congr fun t _ => g2d_mul_apply J₀ _ _

end Mul

section Vec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (N : G3Num) (J₀ : E →L[ℝ] E) (e₀ : E)

local notation "XX" => G1zaX J δ h0 hmono hS hF

/-! ## 1. The vectors with `H_c = kap_τ y` -/

include hβ in
theorem g3b_vec_exists {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 2) (τ : G1ybSh) (y : E) :
    ∃ x : (XX) 0, G1zaCore J F hS hF β c x ∧
      g1za_H J F hS hF β hc0 hc x = fun t => N.kap τ t • y := by
  obtain ⟨K, hK, hκ⟩ := g3b_kapF_smooth N
  obtain ⟨B, -, hB, -, -, h⟩ := g3b_tor_exists J F (h0 := h0) (hmono := hmono) hS hF hβ hK hκ
    hc0 hc τ.2 univ_mem
  obtain ⟨W, -, hW⟩ := h (fun _ => y) contDiffOn_const
  refine ⟨_, (hW τ.1 hB).1, (hW τ.1 hB).2.trans (funext fun t => ?_)⟩
  rw [g3b_kapF_sh]

/-- **The vector of `X_c` with `H_c = kap_τ y`.** -/
def g3bVec {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 2) (τ : G1ybSh) (y : E) : (XX) 0 :=
  (g3b_vec_exists J F (h0 := h0) (hmono := hmono) hS hF hβ N hc0 hc τ y).choose

section

variable {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 2)

local notation "VV" => g3bVec J F (h0 := h0) (hmono := hmono) hS hF hβ N hc0 hc

theorem g3bVec_core (τ : G1ybSh) (y : E) : G1zaCore J F hS hF β c (VV τ y) :=
  (g3b_vec_exists J F (h0 := h0) (hmono := hmono) hS hF hβ N hc0 hc τ y).choose_spec.1

theorem g3bVec_H (τ : G1ybSh) (y : E) :
    g1za_H J F hS hF β hc0 hc (VV τ y) = fun t => N.kap τ t • y :=
  (g3b_vec_exists J F (h0 := h0) (hmono := hmono) hS hF hβ N hc0 hc τ y).choose_spec.2

/-- The vector is determined by its reading. -/
theorem g3bVec_eq {τ : G1ybSh} {y : E} {x : (XX) 0} (hx : G1zaCore J F hS hF β c x)
    (h : ∀ t, g1za_H J F hS hF β hc0 hc x t = N.kap τ t • y) : x = VV τ y :=
  g2d_H_ext J F hS hF hβ hc0 hc hx (g3bVec_core J F hS hF hβ N hc0 hc τ y)
    ((funext h).trans (g3bVec_H J F hS hF hβ N hc0 hc τ y).symm)

/-- **`g3bVec = 0` exactly when `y = 0`**, as `kap_τ(0) > 0`. -/
theorem g3bVec_eq_zero_iff (τ : G1ybSh) (y : E) : VV τ y = 0 ↔ y = 0 := by
  constructor
  · intro h
    have h1 := congrFun (g3bVec_H J F (h0 := h0) (hmono := hmono) hS hF hβ N hc0 hc τ y) 0
    have h2 : g1za_H J F hS hF β hc0 hc (0 : (XX) 0) = fun _ => 0 := by
      have h3 := g2d_H_smul J F (h0 := h0) (hmono := hmono) hS hF (β := β) hc0 hc (0 : ℝ) 0
      rw [zero_smul, zero_smul] at h3
      exact h3
    rw [h, h2] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (N.kap_pos τ).ne'
  · rintro rfl
    have h0' : G1zaCore J F hS hF β c (0 : (XX) 0) := by
      have h3 := g2d_core_smul J F hS hF 0 (g3bVec_core J F (h0 := h0) (hmono := hmono) hS hF hβ N
        hc0 hc τ 0)
      rwa [zero_smul] at h3
    refine (g3bVec_eq J F hS hF hβ N hc0 hc h0' fun t => ?_).symm
    have h3 := g2d_H_smul J F (h0 := h0) (hmono := hmono) hS hF (β := β) hc0 hc (0 : ℝ) 0
    rw [zero_smul, zero_smul] at h3
    exact (congrFun h3 t).trans (smul_zero _).symm

end

/-! ## 2. The vectors over the torus charts -/

section Tor

variable {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 2)

/-- **The vectors over the shape `τ` in the torus chart at `τ₁`.** -/
def g3bTorVec (τ₁ τ : G1ybSh) (l : Fin 24) : (XX) 0 :=
  g3bVec J F hS hF hβ N hc0 hc τ
    (g2d_mul J₀ (conj (g2d_nu τ₁ τ)) (g2d_mul J₀ (conj (N.br τ l)) e₀))

/-- **Near every shape the vectors over a torus chart are the values of sc-smooth maps into `X¹`**,
up to the order. -/
theorem g3b_tor_lift (τ₁ τ₀ : G1ybSh) :
    ∃ (B : Set ℂ) (W : Fin 24 → ℂ → (XX).shift 0), IsOpen B ∧ τ₀.1 ∈ B ∧
      (∀ l, IsScSmooth (E := ScBanach.const ℂ) (F := (XX).shift) B (W l)) ∧
        ∀ τ : G1ybSh, τ.1 ∈ B → ∃ π : Equiv.Perm (Fin 24), ∀ l,
          (XX).toBase 1 (W l τ.1) = g3bTorVec J F hS hF hβ N J₀ e₀ hc0 hc τ₁ τ (π l) := by
  obtain ⟨K, hK, hκ⟩ := g3b_kapF_smooth N
  obtain ⟨V, g, hV, hτ₀, hg, hbr⟩ := N.br_smooth τ₀
  obtain ⟨B, hBo, hB, hBV, -, h⟩ := g3b_tor_exists J F (h0 := h0) (hmono := hmono) hS hF hβ hK hκ
    hc0 hc τ₀.2 (hV.mem_nhds hτ₀)
  have hy : ∀ l, ContDiffOn ℝ ∞ (fun t => g2d_mul J₀ (conj (t + conj τ₁.1))
      (g2d_mul J₀ (conj (g l t)) e₀)) V := fun l =>
    g3b_mul_smooth J₀ (contDiffOn_id.add contDiffOn_const)
      (g3b_mul_smooth J₀ (hg l) contDiffOn_const)
  choose W hW1 hW2 using fun l => h _ (hy l)
  refine ⟨B, W, hBo, hB, hW1, fun τ hτ => ?_⟩
  obtain ⟨π, hπ⟩ := hbr τ (hBV hτ)
  refine ⟨π, fun l => g3bVec_eq J F hS hF hβ N hc0 hc (hW2 l τ.1 hτ).1 fun t => ?_⟩
  rw [(hW2 l τ.1 hτ).2, hπ l]
  exact congrArg (· • _) (g3b_kapF_sh N τ t)

end Tor

/-! ## 3. The vectors over the node chart -/

/-- **The fixed vector `x₀`.** -/
def g3bX0 : (XX) 0 :=
  (XX).toBase 1 (g3b_x0_exists J F (h0 := h0) (hmono := hmono) hS hF hβ N e₀).choose

theorem g3bX0_read (ζ : ℂ) :
    gwIsoFHG_F (g1za_f J F hS hF (g3bX0 J F (h0 := h0) (hmono := hmono) hS hF hβ N e₀)) ζ =
      g3b_Pb N ζ • e₀ :=
  (g3b_x0_exists J F (h0 := h0) (hmono := hmono) hS hF hβ N e₀).choose_spec.2 ζ

/-- The sign `±ε` of the `l`-th value near the node. -/
def g3bSg (l : Fin 24) : ℝ := if l.1 < 12 then N.ε else -N.ε

lemma g3bSg_ne (l : Fin 24) : g3bSg N l ≠ 0 := by
  unfold g3bSg
  split_ifs
  · exact N.ε_pos.ne'
  · exact neg_ne_zero.2 N.ε_pos.ne'

lemma g3bSg_rev (l : Fin 24) : g3bSg N (Fin.rev l) = -g3bSg N l := by
  unfold g3bSg
  have h : (Fin.rev l).1 = 23 - l.1 := by rw [Fin.val_rev]; omega
  by_cases hl : l.1 < 12
  · rw [if_pos hl, if_neg (by omega)]
  · rw [if_neg hl, if_pos (by omega), neg_neg]

/-- **The vectors over the gluing parameter `a`.** -/
def g3bNodeVec (a : ℂ) (ha : ‖a‖ < 1 / 2) (l : Fin 24) : (XX) 0 :=
  haveI := Classical.dec (a = 0)
  if h : a = 0 then g3bSg N l • g3bX0 J F hS hF hβ N e₀
  else g3bVec J F hS hF hβ N h ha (g1yb_sa a) (g2d_mul J₀ (conj (N.br (g1yb_sa a) l)) e₀)

local notation "NV" => g3bNodeVec J F (h0 := h0) (hmono := hmono) hS hF hβ N J₀ e₀

lemma g3bNodeVec_zero {a : ℂ} (ha : ‖a‖ < 1 / 2) (h : a = 0) (l : Fin 24) :
    NV a ha l = g3bSg N l • g3bX0 J F hS hF hβ N e₀ := dif_pos h

lemma g3bNodeVec_ne {a : ℂ} (ha : ‖a‖ < 1 / 2) (h : a ≠ 0) (l : Fin 24) :
    NV a ha l = g3bVec J F hS hF hβ N h ha (g1yb_sa a)
      (g2d_mul J₀ (conj (N.br (g1yb_sa a) l)) e₀) := dif_neg h

/-- **Near a parameter `a₀ ≠ 0` the vectors over the node chart are the values of sc-smooth maps
into `X¹`**, up to the order. -/
theorem g3b_node_lift_ne {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < 1 / 2) :
    ∃ (B : Set ℂ) (W : Fin 24 → ℂ → (XX).shift 0), IsOpen B ∧ a₀ ∈ B ∧
      (∀ l, IsScSmooth (E := ScBanach.const ℂ) (F := (XX).shift) B (W l)) ∧
        ∀ a ∈ B, ∀ ha : ‖a‖ < 1 / 2, ∃ π : Equiv.Perm (Fin 24), ∀ l,
          (XX).toBase 1 (W l a) = NV a ha (π l) := by
  obtain ⟨K, hK, hκ⟩ := g3b_kapF_smooth N
  have hs : g1ya_tau a₀ a₀ = (g1yb_sa a₀).1 := g1ya_tau_self a₀
  obtain ⟨V, g, hV, hτ₀, hg, hbr⟩ := N.br_smooth (g1yb_sa a₀)
  have hτ : ContDiffOn ℝ ∞ (g1ya_tau a₀) (gwIsoPa_W a₀) :=
    contDiffOn_const.add ((gwIsoPa_shape_contDiffOn a₀).mono fun a ha => ha.1)
  have hO : IsOpen (gwIsoPa_W a₀ ∩ g1ya_tau a₀ ⁻¹' V) :=
    hτ.continuousOn.isOpen_inter_preimage (gwIsoPa_isOpen_W a₀) hV
  have hmem : a₀ ∈ gwIsoPa_W a₀ ∩ g1ya_tau a₀ ⁻¹' V :=
    ⟨gwIsoPa_mem_W ha0 ha1, by rw [mem_preimage, hs]; exact hτ₀⟩
  obtain ⟨B, hBo, hB, hBV, -, h⟩ := g3b_node_exists J F (h0 := h0) (hmono := hmono) hS hF hβ hK hκ
    ha0 ha1 (hO.mem_nhds hmem)
  have hy : ∀ l, ContDiffOn ℝ ∞ (fun a => g2d_mul J₀ (conj (g l (g1ya_tau a₀ a))) e₀)
      (gwIsoPa_W a₀ ∩ g1ya_tau a₀ ⁻¹' V) := fun l =>
    g3b_mul_smooth J₀ ((hg l).comp (hτ.mono inter_subset_left) inter_subset_right) contDiffOn_const
  choose W hW1 hW2 using fun l => h _ (hy l)
  refine ⟨B, W, hBo, hB, hW1, fun a haB ha => ?_⟩
  have hne : a ≠ 0 := gwIsoPa_W_ne (hBV haB).1
  obtain ⟨m, hm⟩ := g1ya_tau_eq ha0 ha1 hne ha
  -- the shape near `τ(a₀)` which is equivalent to `τ(a)`
  have hsm : (g1yb_tr m • g1yb_sa a).1 = g1ya_tau a₀ a := (g1yb_tr_smul m (g1yb_sa a)).trans hm.symm
  obtain ⟨π₁, hπ₁⟩ := hbr (g1yb_tr m • g1yb_sa a) (by rw [hsm]; exact (hBV haB).2)
  obtain ⟨π₂, hπ₂⟩ := N.br_smul (g1yb_tr m) (g1yb_sa a)
  have hbr' : ∀ l, g l (g1ya_tau a₀ a) = N.br (g1yb_sa a) (π₂⁻¹ (π₁ l)) := fun l => by
    have h1 := hπ₂ (π₂⁻¹ (π₁ l))
    rw [show π₂ (π₂⁻¹ (π₁ l)) = π₁ l from π₂.apply_symm_apply _] at h1
    rw [g1ye_c_tr, inv_one, one_mul, hπ₁, hsm] at h1
    exact h1
  refine ⟨π₂⁻¹ * π₁, fun l => ?_⟩
  rw [g3bNodeVec_ne J F hS hF hβ N J₀ e₀ ha hne]
  obtain ⟨h1, h2⟩ := hW2 l a haB hne ha
  refine g3bVec_eq J F hS hF hβ N hne ha h1 fun t => ?_
  obtain ⟨ζ, rfl⟩ : ∃ ζ, g1ya_pi (g1ya_shape a) ζ = t := gwIsoT_pi_surjective (gwIsoT_P a) t
  rw [h2 ζ, hbr' l]
  refine congrArg (· • _) ?_
  have h3 : g1yb_sl (g1yb_tr m) (g1ya_pi (g1ya_shape a) ζ) = g1ya_pi (g1ya_tau a₀ a) ζ := by
    rw [hm]; exact g1ya_shear_pi m (g1ya_shape a) ζ
  rw [← hsm, g3b_kapF_sh, hsm, ← h3]
  exact N.kap_smul (g1yb_tr m) (g1yb_sa a) _

/-- **Near `a = 0` the vectors over the node chart are constant**, up to the order: for `|a| < ρ`
they are the vectors `±ε x₀`, with `x₀` a smooth point. -/
theorem g3b_node_lift_zero : ∃ ρ > 0, ∃ W : Fin 24 → (XX).shift 0,
    (∀ l, IsScSmooth (E := ScBanach.const ℂ) (F := (XX).shift) univ fun _ => W l) ∧
      (∀ l, (XX).toBase 1 (W l) = g3bSg N l • g3bX0 J F hS hF hβ N e₀) ∧
        ∀ a, ‖a‖ < ρ → ∀ ha : ‖a‖ < 1 / 2, ∃ π : Equiv.Perm (Fin 24), ∀ l,
          (XX).toBase 1 (W l) = NV a ha (π l) := by
  obtain ⟨ρ, hρ, hlen⟩ := g3b_len_large N.h₀
  set x₁ := (g3b_x0_exists J F (h0 := h0) (hmono := hmono) hS hF hβ N e₀).choose with hx₁
  have hsm := (g3b_x0_exists J F (h0 := h0) (hmono := hmono) hS hF hβ N e₀).choose_spec.1
  have hb : ∀ l, (XX).toBase 1 (g3bSg N l • x₁) =
      g3bSg N l • g3bX0 J F (h0 := h0) (hmono := hmono) hS hF hβ N e₀ := fun l => map_smul _ _ _
  refine ⟨ρ, hρ, fun l => g3bSg N l • x₁, fun l => ?_, hb, fun a haρ ha => ?_⟩
  · exact IsScSmooth.comp (F := (XX).shift) (isScDomain_univ _) (isScDomain_univ _)
      ((ScOperator.smulOp (XX).shift (g3bSg N l)).isScSmooth (isScDomain_univ _)) hsm
      (mapsTo_univ _ _)
  · by_cases h : a = 0
    · exact ⟨1, fun l => (hb l).trans (g3bNodeVec_zero J F hS hF hβ N J₀ e₀ ha h l).symm⟩
    · have hh := hlen a h haρ
      obtain ⟨π, hπ⟩ := N.br_cusp (g1yb_sa a) (by rw [g1yb_sa_re h ha]; exact hh)
      refine ⟨π, fun l => (hb l).trans ?_⟩
      rw [g3bNodeVec_ne J F hS hF hβ N J₀ e₀ ha h]
      have hr := g3bX0_read J F (h0 := h0) (hmono := hmono) hS hF hβ N e₀
      refine g3bVec_eq J F hS hF hβ N h ha
        (g2d_core_smul J F hS hF _ (g3b_x0_core J F hS hF hβ hr h ha)) fun t => ?_
      rw [g2d_H_smul, Pi.smul_apply, g3b_x0_H J F hS hF hβ hr h ha hh, smul_comm]
      congr 1
      have e : N.br (g1yb_sa a) (π l) = ((g3bSg N l : ℝ) : ℂ) := by
        rw [hπ l, g3bSg]
        split_ifs <;> simp
      rw [e, Complex.conj_ofReal, g2d_mul_apply, Complex.ofReal_re, Complex.ofReal_im, zero_smul,
        add_zero]

/-- **At `a = 0` no vector vanishes** for `e₀ ≠ 0`. -/
theorem g3bNodeVec_zero_ne (he : e₀ ≠ 0) {a : ℂ} (ha : ‖a‖ < 1 / 2) (h : a = 0) (l : Fin 24) :
    NV a ha l ≠ 0 := by
  rw [g3bNodeVec_zero J F hS hF hβ N J₀ e₀ ha h]
  exact smul_ne_zero (g3bSg_ne N l)
    (g3b_x0_ne J F hS hF (g3bX0_read J F (h0 := h0) (hmono := hmono) hS hF hβ N e₀) he)

end Vec

end GWMemoir
