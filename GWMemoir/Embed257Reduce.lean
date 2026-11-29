import GWMemoir.CutoffChange257

/-!
# Theorem 2.57: reduction to the one-sided pull-backs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
and Appendix 5.1, formula (5.3) and the maps (M1)–(M4).

**The idea.**  For `a ≠ 0` the solution of `⊕_a(η) = w`, `⊖_a(η) = 0`, `w = ⊕'_b(ξ) ∘ φ`, is
`η = Φ_a⁻¹(w, 0)`.  If `ζ ∈ E` is any element with `⊕_a(ζ) = w`, then `η = Φ_a⁻¹(⊕_a ζ, 0) = π_a ζ`.
Since `⊕_a ζ = c + β_a ζ⁺ + (1 - β_a) ζ⁻(s - R, t - ϑ)` on `Z_a`, and `β_a = β(s - R/2)` is `1`
for `s ≤ R/2 - 1` and `0` for `s ≥ R/2 + 1`, it suffices that

* `c + ζ⁺ = w` on `(0, R(a)/2 + 1) × S¹` and
* `c + ζ⁻(s - R, t - ϑ) = w` on `(R(a)/2 - 1, R(a)) × S¹`,

with `c` the asymptotic constant of `ξ` (the map (M1)).  So Theorem 2.57 follows from Theorem
2.49(2) (`π` is sc-smooth) once there are sc-smooth maps `(a, v, ξ) ↦ ζ^±` with these two
properties (and `ζ^± = (ξ^± - c) ∘ φ^±_{(0,v)}` at `a = 0`).  These are the one-sided
pull-backs: on the window `s < R(a)/2 + 1` the function `w - c` is
`β'_b(φ) u⁺(φ) + (1 - β'_b(φ)) u⁻(φ - (R', ϑ'))`, the sum of the maps (M3) and (M4) without the
factor `β_a/γ_a`.  The circle average (M2) and the factors `β_a/γ_a`, `1 - β_a/γ_a` of (5.3) are
the formula (2.10) for `π_a`, so they are absorbed in Theorem 2.49(2).

## Main results

* `em257_PullCondP`, `em257_PullCondM`: the window conditions for `ζ⁺`, `ζ⁻`.
* `em257_PullP D`, `em257_PullM D`: there are sc-smooth maps `dom ⊕ E' → H(ℝ^± × S¹)` satisfying
  them (named propositions about the data `D`).
* `em257_solves_pi`: `π_a(c, ζ⁺, ζ⁻)` solves the equations of `Φ`.
* **`memoir_theorem_2_57_of_pull`**: `em257_PullP D → em257_PullM D → MemoirTheorem257 D`, for
  every family `D` (no normal form needed), any two cut-offs, `0 < δ₀`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

section Pull

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "Ep" => scPair δ h0 hmono
local notation "Hp" => scHalfPos δ h0 hmono
local notation "Hn" => scHalfNeg δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

/-- **The window condition on the `+` side**: `c + ζ⁺ = ⊕'_b(ξ) ∘ φ` on `(0, R(a)/2 + 1) × S¹`
for `a ≠ 0`; `ζ⁺ = (ξ⁺ - c) ∘ φ⁺` on `ℝ⁺ × S¹` for `a = 0`. -/
def em257_PullCondP (a b : ℂ) (fp : ℝ × ℝ → ℝ × ℝ) (ξ : Ep 0) (ζ : Hp 0) : Prop :=
  if a = 0 then
    ∀ u u' : H (3 + 0) (hdm 0), qP δ h0 hmono 0 u = ξ.2.1 → qP δ h0 hmono 0 u' = ζ →
      ∀ᵐ x ∂cyl, 0 < x.1 → (vl u') x = (vl u) (fp x)
  else if h : ‖a‖ < 1 / 2 ∧ b ≠ 0 ∧ ‖b‖ < 1 / 2 then
    ∀ U u' : H (3 + 0) (hdm 0),
      qZ δ h0 hmono (R := glLength b) 0 U =
        (Phi δ h0 hmono hβ' (two_le_glLength h.2.1 h.2.2) (glTwist b) 0 ξ).1 →
      qP δ h0 hmono 0 u' = ζ →
      ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (glLength a / 2 + 1) → ξ.1 + (vl u') x = (vl U) (fp x)
  else False

/-- **The window condition on the `-` side**: `c + ζ⁻(s - R, t - ϑ) = ⊕'_b(ξ) ∘ φ` on
`(R(a)/2 - 1, R(a)) × S¹` for `a ≠ 0`; `ζ⁻ = (ξ⁻ - c) ∘ φ⁻` on `ℝ⁻ × S¹` for `a = 0`. -/
def em257_PullCondM (a b : ℂ) (fp fm : ℝ × ℝ → ℝ × ℝ) (ξ : Ep 0) (ζ : Hn 0) : Prop :=
  if a = 0 then
    ∀ v v' : H (3 + 0) (hdm 0), qN δ h0 hmono 0 v = ξ.2.2 → qN δ h0 hmono 0 v' = ζ →
      ∀ᵐ x ∂cyl, x.1 < 0 → (vl v') x = (vl v) (fm x)
  else if h : ‖a‖ < 1 / 2 ∧ b ≠ 0 ∧ ‖b‖ < 1 / 2 then
    ∀ U v' : H (3 + 0) (hdm 0),
      qZ δ h0 hmono (R := glLength b) 0 U =
        (Phi δ h0 hmono hβ' (two_le_glLength h.2.1 h.2.2) (glTwist b) 0 ξ).1 →
      qN δ h0 hmono 0 v' = ζ →
      ∀ᵐ x ∂cyl, x.1 ∈ Ioo (glLength a / 2 - 1) (glLength a) →
        ξ.1 + (vl v') (shT (glLength a) (glTwist a) x) = (vl U) (fp x)
  else False

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The one-sided pull-back on the `+` side exists and is sc-smooth.** -/
def em257_PullP (D : tr257_Data W) : Prop :=
  ∃ Z : ((ScBanach.const (ℂ × W)).prod Ep) 0 → Hp 0, IsScSmooth (famDom Ep D.dom) Z ∧
    ∀ q ∈ famDom Ep D.dom, em257_PullCondP δ h0 hmono hβ' q.1.1 (D.b q.1)
      (tr257_cylMap (D.Fp q.1)) q.2 (Z q)

/-- **The one-sided pull-back on the `-` side exists and is sc-smooth.** -/
def em257_PullM (D : tr257_Data W) : Prop :=
  ∃ Z : ((ScBanach.const (ℂ × W)).prod Ep) 0 → Hn 0, IsScSmooth (famDom Ep D.dom) Z ∧
    ∀ q ∈ famDom Ep D.dom, em257_PullCondM δ h0 hmono hβ' q.1.1 (D.b q.1)
      (tr257_cylMap (D.Fp q.1)) (tr257_cylMap (D.Fm q.1)) q.2 (Z q)

variable {δ h0 hmono}

/-- The glued values of `β · A + (1 - β) · B` when `A` and `B` are right where they are used. -/
lemma em257_mix {β : ℝ → ℝ} (hβ : IsCutoff β) {R s A B Y : ℝ}
    (hA : s < R / 2 + 1 → A = Y) (hB : R / 2 - 1 < s → B = Y) :
    βa β R s * A + (1 - βa β R s) * B = Y := by
  simp only [βa]
  by_cases h1 : s < R / 2 + 1
  · by_cases h2 : R / 2 - 1 < s
    · rw [hA h1, hB h2]; ring
    · rw [hβ.one_of_le _ (by linarith), hA h1]; ring
  · rw [hβ.zero_of_ge (by linarith), hB (by linarith)]; ring

/-- **`π_a(c, ζ⁺, ζ⁻)` solves the equations of `Φ`**, if `ζ^±` satisfy the window conditions. -/
theorem em257_solves_pi {a b : ℂ} {fp fm : ℝ × ℝ → ℝ × ℝ} (ha2 : ‖a‖ < 1 / 2)
    (hb : a ≠ 0 → b ≠ 0 ∧ ‖b‖ < 1 / 2) {ξ : Ep 0} {ζp : Hp 0} {ζm : Hn 0}
    (hP : em257_PullCondP δ h0 hmono hβ' a b fp ξ ζp)
    (hM : em257_PullCondM δ h0 hmono hβ' a b fp fm ξ ζm) :
    tr257_Solves δ h0 hmono hβ hβ' a b fp fm ξ (piSc δ h0 hmono hβ (a, (ξ.1, ζp, ζm))) := by
  unfold em257_PullCondP at hP
  unfold em257_PullCondM at hM
  unfold tr257_Solves
  by_cases ha : a = 0
  · rw [if_pos ha] at hP hM
    rw [dif_pos ha]
    have e : piSc δ h0 hmono hβ (a, (ξ.1, ζp, ζm)) = (ξ.1, ζp, ζm) := by
      rw [ha]; exact piSc_zero δ h0 hmono hβ _
    rw [e]
    intro u u' v v' hu hu' hv hv'
    refine ⟨?_, ?_⟩
    · filter_upwards [hP u u' hu hu'] with x hx hx0
      exact congrArg (fun r => ξ.1 + r) (hx hx0)
    · filter_upwards [hM v v' hv hv'] with x hx hx0
      exact congrArg (fun r => ξ.1 + r) (hx hx0)
  · obtain ⟨hb0, hb2⟩ := hb ha
    have hc : ‖a‖ < 1 / 2 ∧ b ≠ 0 ∧ ‖b‖ < 1 / 2 := ⟨ha2, hb0, hb2⟩
    rw [if_neg ha, dif_pos hc] at hP hM
    rw [dif_neg ha, dif_pos ⟨ha2, hb0, hb2⟩]
    have hR2 := two_le_glLength ha ha2
    have e : piSc δ h0 hmono hβ (a, (ξ.1, ζp, ζm)) =
        piLvl δ h0 hmono hβ hR2 (glTwist a) 0 (ξ.1, ζp, ζm) := by
      unfold piSc; rw [dif_pos ⟨ha, ha2⟩]
    rw [e]
    refine ⟨fun U V hU hV => ?_, antiGlue_piLvl δ h0 hmono hβ _ _ 0 _⟩
    have hV' := hV.trans (glue_piLvl δ h0 hmono hβ hR2 (glTwist a) 0 (ξ.1, ζp, ζm))
    obtain ⟨u', hu'⟩ : ∃ u', qP δ h0 hmono 0 u' = ζp := Submodule.mkQ_surjective _ ζp
    obtain ⟨v', hv'⟩ : ∃ v', qN δ h0 hmono 0 v' = ζm := Submodule.mkQ_surjective _ ζm
    have hrep := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ hR2 (glTwist a) ξ.1 u' v'
    rw [hu', hv'] at hrep
    have eV := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioo 0 (glLength a))
      (hI := measurableSet_Ioo) (m := 0) (hV'.trans hrep)
    have hg := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ (glLength a) (glLength a)
      (glTwist a) ξ.1 u' v'
    filter_upwards [eV, hg, hP U u' hU hu', hM U v' hU hv'] with x x1 x2 x3 x4 hx
    rw [x1 hx, x2, chiZ_one ⟨hx.1.le, hx.2.le⟩]
    have key := em257_mix hβ (R := glLength a) (s := x.1) (A := ξ.1 + (vl u') x)
      (B := ξ.1 + (vl v') (shT (glLength a) (glTwist a) x)) (Y := (vl U) (fp x))
      (fun h => x3 ⟨hx.1, h⟩) (fun h => x4 ⟨h, hx.2⟩)
    rw [← key]; ring

variable (δ h0 hmono)

/-- `(a, v, ξ) ↦ c`, the asymptotic constant (the map (M1)), as an sc-operator. -/
def em257_constOp : ScOperator ((ScBanach.const (ℂ × W)).prod Ep) (ScBanach.const ℝ) :=
  (ScBanach.prodFstOp (ScBanach.const ℝ)
    ((scHalfPos δ h0 hmono).prod (scHalfNeg δ h0 hmono))).comp
    (ScBanach.prodSndOp (ScBanach.const (ℂ × W)) Ep)

/-- The map `(a, v, ξ) ↦ (a, (c, ζ⁺, ζ⁻))`. -/
def em257_Y (Zp : ((ScBanach.const (ℂ × W)).prod Ep) 0 → Hp 0)
    (Zm : ((ScBanach.const (ℂ × W)).prod Ep) 0 → Hn 0) :
    ((ScBanach.const (ℂ × W)).prod Ep) 0 → ((ScBanach.const ℂ).prod Ep) 0 :=
  Polyfold.scPair (tr257_fstA δ h0 hmono 0)
    (Polyfold.scPair (em257_constOp δ h0 hmono 0) (Polyfold.scPair Zp Zm))

lemma em257_Y_apply (Zp : ((ScBanach.const (ℂ × W)).prod Ep) 0 → Hp 0)
    (Zm : ((ScBanach.const (ℂ × W)).prod Ep) 0 → Hn 0)
    (q : ((ScBanach.const (ℂ × W)).prod Ep) 0) :
    em257_Y δ h0 hmono Zp Zm q = (q.1.1, (q.2.1, Zp q, Zm q)) := rfl

/-- **Theorem 2.57 from the one-sided pull-backs** (Memoir p. 58, Appendix 5.1): for every family
`D`, any two cut-offs and `0 < δ₀`, if the one-sided pull-backs `ζ^±` exist as sc-smooth maps
(`em257_PullP`, `em257_PullM`), then `Φ` is sc-smooth.  The proof is `Φ = π ∘ Y`,
`Y(a, v, ξ) = (a, (c, ζ⁺, ζ⁻))`, and Theorem 2.49(2). -/
theorem memoir_theorem_2_57_of_pull (hδ : 0 < δ 0) {D : tr257_Data W}
    (hP : em257_PullP δ h0 hmono hβ' D) (hM : em257_PullM δ h0 hmono hβ' D) :
    MemoirTheorem257 δ h0 hmono hβ hβ' D := by
  obtain ⟨Zp, hZp, hcP⟩ := hP
  obtain ⟨Zm, hZm, hcM⟩ := hM
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  have hV : IsScDomain ((ScBanach.const ℂ).prod Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2} := by
    rw [← Glue249.famDom_ballπ_pair]
    exact isScDomain_famDom (isOpen_ballπ _)
  have hY : IsScSmooth (famDom Ep D.dom) (em257_Y δ h0 hmono Zp Zm) :=
    IsScSmooth.scPair hU ((tr257_fstA δ h0 hmono).isScSmooth hU)
      (IsScSmooth.scPair hU ((em257_constOp δ h0 hmono).isScSmooth hU)
        (IsScSmooth.scPair hU hZp hZm))
  have hcomp := IsScSmooth.comp hU hV (memoir_theorem_2_49_two δ h0 hmono hβ hδ) hY
    fun q hq => by
      change ‖(em257_Y δ h0 hmono Zp Zm q).1‖ < 1 / 2
      rw [em257_Y_apply]
      exact tr257_lt_half (D := D) (p := q.1) hq
  refine hcomp.congr hU fun q hq => ?_
  symm
  apply tr257_sol_eq
  exact em257_solves_pi hβ hβ' (tr257_lt_half (D := D) hq)
    (fun ha => ⟨D.b_ne q.1 hq ha, D.b_lt q.1 hq⟩) (hcP q hq) (hcM q hq)

end Pull

end Trans257

end GWMemoir.Neck
