import GWMemoir.P1NN73

/-!
# The neck part of the transition between two ghost-bubble charts: the glued identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the glued map
`⊕_a(c, [u], [v]) = c + β_a u + (1 − β_a) v(· − R, · − ϑ)` on `Z_a`), §2.6, Theorem 2.57 (the
equations of `Φ`), and Lemmas 3.14–3.17 (transitions between ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`).

The neck part of the transition (`GWMemoir.P1NN72`) is `η = Φ(P(a, x), ξ)` with input
`ξ = [Ξ(a, NB x + b)]_k`.  Here the identities behind the relation `u_{F q} ∘ μ_p = u_q` of the
transition are proved on the level of the node pairs:

* **`p1nex_phi_Qk_rep`**: for a node pair `ξ₀ ∈ D₂` (whole-cylinder representatives), every
  representative `U` of the glued part `⊕_{R,ϑ}[ξ₀]_k ∈ H³(Z_a)` agrees a.e. on `(0, R) × S¹` with
  `p1ndtGl β R ϑ ξ₀ k`;
* **`p1nex_glue_input`**: for `0 < |a| < 1/2`, every representative of `⊕_a [Ξ(a, ξ₀)]_k` agrees
  a.e. on `(0, R(a)) × S¹` with `G(⊕_a ξ₀)_k` (the adjusted target change commutes with gluing,
  `GWMemoir.p1ndt_glue_Xi`);
* **`p1nex_solves_ne`**: the equations of `Φ` at a parameter `α ≠ 0` with `b ≠ 0`: the glued
  part of `η` is the glued part of `ξ` composed with the embedding `φ` (for any two
  representatives), and the anti-glued part of `η` vanishes;
* **`p1nex_neck_glued`**: together, for the input of the transition: there is a representative
  `U` of `⊕_a ξ` with `U = G(⊕_a(NB x + b))_k` a.e. on `(0, R(a)) × S¹`, every representative `V`
  of `⊕_α η` satisfies `V = U ∘ φ` a.e. on `(0, R(α)) × S¹`, and `⊖_α η = 0`.

Witnesses: `p1nex_exists_rep` (every class has a representative, so the hypotheses on `U` are
satisfiable) and `p1nex_solves_ne_witness` (the equations at `α = b = 1/4`, `ξ = η = 0`).
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

section Rep

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-! ## 1. The classes of one coordinate -/

/-- **`[ξ₀]_k = (c_k, [u_k], [v_k])`.** -/
lemma p1nex_Qk_eq (ξ₀ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) :
    p1nexQk δ h0 hmono k 0 ξ₀ =
      (p1ndtCv δ h0 hmono 0 ξ₀ k, qP δ h0 hmono 0 (p1ndtUv δ h0 hmono 0 ξ₀ k),
        qN δ h0 hmono 0 (p1ndtVv δ h0 hmono 0 ξ₀ k)) := by
  fin_cases k
  · exact Glue249.Qrep_apply δ h0 hmono 0 _ _
  · exact Glue249.Qrep_apply δ h0 hmono 0 _ _

lemma p1nex_val_eq (u : H (3 + 0) (hdm 0)) : (vl u) = (H.val u : ℝ × ℝ → ℝ) := rfl

/-- **The glued part of `[ξ₀]_k`**: every representative `U` of `⊕_{R,ϑ}[ξ₀]_k` agrees a.e. on
`(0, R) × S¹` with the glued representative `p1ndtGl β R ϑ ξ₀ k`. -/
theorem p1nex_phi_Qk_rep {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) (ξ₀ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2)
    {U : H (3 + 0) (hdm 0)}
    (hU : qZ δ h0 hmono (R := R) 0 U =
      (Phi δ h0 hmono hβ hR2 ϑ 0 (p1nexQk δ h0 hmono k 0 ξ₀)).1) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 R → (vl U) x = p1ndtGl β δ h0 hmono R ϑ ξ₀ k x := by
  have hrep := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ hR2 ϑ
    (p1ndtCv δ h0 hmono 0 ξ₀ k) (p1ndtUv δ h0 hmono 0 ξ₀ k) (p1ndtVv δ h0 hmono 0 ξ₀ k)
  rw [← p1nex_Qk_eq] at hrep
  have eU := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono)
    (I := Ioo 0 R) (hI := measurableSet_Ioo) (m := 0) (hU.trans hrep)
  have hg := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ R R ϑ
    (p1ndtCv δ h0 hmono 0 ξ₀ k) (p1ndtUv δ h0 hmono 0 ξ₀ k) (p1ndtVv δ h0 hmono 0 ξ₀ k)
  filter_upwards [eU, hg] with x x1 x2 hx
  rw [x1 hx, x2, chiZ_one ⟨hx.1.le, hx.2.le⟩, p1ndtGl, βa, mul_one]
  rfl

/-! ## 2. The input of the transition -/

/-- **The glued input**: for `0 < |a| < 1/2`, every representative `U` of
`⊕_a [Ξ(a, ξ₀)]_k` agrees a.e. on `(0, R(a)) × S¹` with `G(⊕_a ξ₀)_k`. -/
theorem p1nex_glue_input {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
    (ξ₀ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) {U : H (3 + 0) (hdm 0)}
    (hU : qZ δ h0 hmono (R := glLength a) 0 U =
      (Phi δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) 0
        (p1nexQk δ h0 hmono k 0 (p1ndtXi hG hβ δ h0 hmono hW (a, ξ₀)))).1) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (glLength a) →
      (vl U) x = G (fun j => p1ndtGl β δ h0 hmono (glLength a) (glTwist a) ξ₀ j x) k := by
  filter_upwards [p1nex_phi_Qk_rep hβ δ h0 hmono (two_le_glLength ha ha') (glTwist a) _ k hU,
    p1ndt_glue_Xi hG hβ δ h0 hmono hW ha ha' ξ₀ k] with x e1 e2 hx
  rw [e1 hx]
  exact e2

end Rep

/-! ## 3. The equations of `Φ` at a nonzero parameter -/

section Solves

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The equations of `Φ` at `α ≠ 0`** (`|α| < 1/2`, `b ≠ 0`, `|b| < 1/2`): for any
representatives `U` of `⊕'_b ξ` and `V` of `⊕_α η`, `V = U ∘ φ⁺` a.e. on `(0, R(α)) × S¹`; and
`⊖_α η = 0`. -/
theorem p1nex_solves_ne {α b : ℂ} {fp fm : ℝ × ℝ → ℝ × ℝ} {ξ η : Ep 0} (hα : α ≠ 0)
    (hα' : ‖α‖ < 1 / 2) (hb : b ≠ 0) (hb' : ‖b‖ < 1 / 2)
    (hS : tr257_Solves δ h0 hmono hβ hβ' α b fp fm ξ η) :
    (∀ U V : H (3 + 0) (hdm 0),
      qZ δ h0 hmono (R := glLength b) 0 U =
        (Phi δ h0 hmono hβ' (two_le_glLength hb hb') (glTwist b) 0 ξ).1 →
      qZ δ h0 hmono (R := glLength α) 0 V =
        (Phi δ h0 hmono hβ (two_le_glLength hα hα') (glTwist α) 0 η).1 →
      ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (glLength α) → (vl V) x = (vl U) (fp x)) ∧
    (Phi δ h0 hmono hβ (two_le_glLength hα hα') (glTwist α) 0 η).2 = 0 := by
  unfold tr257_Solves at hS
  rw [dif_neg hα, dif_pos ⟨hα', hb, hb'⟩] at hS
  exact hS

/-- Every class in `H³(Z_a)` has a representative. -/
lemma p1nex_exists_rep {R : ℝ} (w : (scFin δ h0 hmono R) 0) :
    ∃ U : H (3 + 0) (hdm 0), qZ δ h0 hmono (R := R) 0 U = w :=
  Submodule.mkQ_surjective _ w

/-- A representative of the class `0` vanishes a.e. on `(0, R) × S¹`. -/
lemma p1nex_rep_zero {R : ℝ} {U : H (3 + 0) (hdm 0)} (hU : qZ δ h0 hmono (R := R) 0 U = 0) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 R → (vl U) x = 0 := by
  have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioo 0 R)
    (hI := measurableSet_Ioo) (m := 0) (u := U) (u' := 0)
    (hU.trans (Submodule.Quotient.mk_zero _).symm)
  have hz : (vl (0 : H (3 + 0) (hdm 0))) =ᵐ[cyl] 0 := by
    rw [map_zero]; exact Lp.coeFn_zero _ _ _
  filter_upwards [e, hz] with x hx hx0 hxI
  exact (hx hxI).trans hx0

/-- **The hypotheses of `p1nex_solves_ne` are satisfiable**: `α = b = 1/4`, `φ = id`,
`ξ = η = 0`. -/
theorem p1nex_solves_ne_witness :
    tr257_Solves δ h0 hmono hβ hβ' (1 / 4 : ℂ) (1 / 4 : ℂ) id id (0 : Ep 0) 0 := by
  have h1 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have h2 : ‖(1 / 4 : ℂ)‖ < 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num
  unfold tr257_Solves
  rw [dif_neg h1, dif_pos ⟨h2, h1, h2⟩]
  refine ⟨fun U V hU hV => ?_, by rw [map_zero]; rfl⟩
  rw [map_zero] at hU hV
  filter_upwards [p1nex_rep_zero δ h0 hmono (hU.trans rfl),
    p1nex_rep_zero δ h0 hmono (hV.trans rfl)] with x e1 e2 hx
  rw [e2 hx, id, e1 hx]

end Solves

/-! ## 4. The glued identity for the input of the transition -/

section Glued

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β γ : ℝ → ℝ} (hβ : IsCutoff β)
  (hγ : IsCutoff γ)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The glued identity of the neck part.**  Let `0 < |a| < 1/2`, `ξ₀ ∈ D₂`, and let `η` solve
the equations of the parameter `α ≠ 0` (`|α| < 1/2`), the target parameter `a`, the embedding
`φ`, and the input `ξ = [Ξ(a, ξ₀)]_k` (glued with the cut-off of `Ξ`).  Then there is a
representative `U` of `⊕_a ξ` with `U = G(⊕_a ξ₀)_k` a.e. on `(0, R(a)) × S¹`; every
representative `V` of `⊕_α η` satisfies `V = U ∘ φ` a.e. on `(0, R(α)) × S¹`; and `⊖_α η = 0`. -/
theorem p1nex_neck_glued {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
    (ξ₀ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) {α : ℂ} (hα : α ≠ 0) (hα' : ‖α‖ < 1 / 2)
    {fp fm : ℝ × ℝ → ℝ × ℝ} {η : (scPair δ h0 hmono) 0}
    (hS : tr257_Solves δ h0 hmono hγ hβ α a fp fm
      (p1nexQk δ h0 hmono k 0 (p1ndtXi hG hβ δ h0 hmono hW (a, ξ₀))) η) :
    ∃ U : H (3 + 0) (hdm 0),
      qZ δ h0 hmono (R := glLength a) 0 U =
        (Phi δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) 0
          (p1nexQk δ h0 hmono k 0 (p1ndtXi hG hβ δ h0 hmono hW (a, ξ₀)))).1 ∧
      (∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (glLength a) →
        (vl U) x = G (fun j => p1ndtGl β δ h0 hmono (glLength a) (glTwist a) ξ₀ j x) k) ∧
      (∀ V : H (3 + 0) (hdm 0),
        qZ δ h0 hmono (R := glLength α) 0 V =
          (Phi δ h0 hmono hγ (two_le_glLength hα hα') (glTwist α) 0 η).1 →
        ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (glLength α) → (vl V) x = (vl U) (fp x)) ∧
      (Phi δ h0 hmono hγ (two_le_glLength hα hα') (glTwist α) 0 η).2 = 0 := by
  obtain ⟨U, hU⟩ := p1nex_exists_rep δ h0 hmono
    (Phi δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) 0
      (p1nexQk δ h0 hmono k 0 (p1ndtXi hG hβ δ h0 hmono hW (a, ξ₀)))).1
  obtain ⟨hV, h2⟩ := p1nex_solves_ne δ h0 hmono hγ hβ hα hα' ha ha' hS
  exact ⟨U, hU, p1nex_glue_input hG hβ δ h0 hmono hW ha ha' ξ₀ k hU,
    fun V hV' => hV U V hU hV', h2⟩

end Glued

end GWMemoir
