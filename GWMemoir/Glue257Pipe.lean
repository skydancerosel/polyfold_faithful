import GWMemoir.Wide257Pull

/-!
# Theorem 2.57: the one-sided pull-backs from any two half-plane maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58).

`GWMemoir.Neck.Trans257.memoir_theorem_2_57_of_wideLifts` composes the localized gluing on the
`b`-neck with the maps `u ↦ u ∘ ψ^±` of Theorem 5.1, for lifts `ψ^±` of `φ^±` to the whole
cylinder.  The argument uses only four properties of these two maps: they are sc-smooth, on
representatives they are `u ↦ u ∘ φ^±` on the windows of `wide257_Lifts D τ`, and composition
with `φ^±` respects equality almost everywhere on these windows.  Here the two maps are any maps
`W^± : (D_ε × V) ⊕ H^±_0 → H^±_0` with these properties (`glue257_HalfMaps`), so that they can be
built without lifts to the whole cylinder (`GWMemoir.Glue257Germ`).

## Main results

* `glue257_HalfMaps`: the four properties (a named proposition about `W^±` and the data).
* `glue257_isScSmooth_Zp`, `glue257_isScSmooth_Zm`: the maps `ζ^±` are sc-smooth.
* **`glue257_pullP`, `glue257_pullM`**: they are one-sided pull-backs.
* **`memoir_theorem_2_57_of_halfMaps`**: Theorem 2.57 for every family with such maps and the
  condition `wide257_Middle D τ`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

open Glue249

/-! ## 1. The hypothesis -/

section Hyp

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "Hp" => scHalfPos δ h0 hmono
local notation "Hn" => scHalfNeg δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **Two half-plane maps for `φ^±`**: sc-smooth maps `W^± : (D_ε × V) ⊕ H^±_0 → H^±_0` which on
representatives are `u ↦ u ∘ φ^±` on `0 < s < min(R(a), R(a)/2 + |τ| + 1)` and on
`max(-R(a), -(R(a)/2 + |τ| + 1)) < s' < 0` (all of `ℝ^±` for `a = 0`), and such that composition
with `φ^±` respects equality almost everywhere on these windows. -/
structure glue257_HalfMaps (D : tr257_Data W) (τ : ℝ)
    (Wp : ((ScBanach.const (ℂ × W)).prod Hp) 0 → Hp 0)
    (Wm : ((ScBanach.const (ℂ × W)).prod Hn) 0 → Hn 0) : Prop where
  smoothP : IsScSmooth (famDom Hp D.dom) Wp
  smoothM : IsScSmooth (famDom Hn D.dom) Wm
  repP : ∀ p ∈ D.dom, ∀ u : H (3 + 0) (hdm 0), ∃ w : H (3 + 0) (hdm 0),
    Wp (p, qP δ h0 hmono 0 u) = qP δ h0 hmono 0 w ∧
    ∀ᵐ x ∂cyl, 0 < x.1 → (p.1 = 0 ∨ (x.1 < glLength p.1 ∧ x.1 < glLength p.1 / 2 + |τ| + 1)) →
      (vl w) x = (vl u) (tr257_cylMap (D.Fp p) x)
  repM : ∀ p ∈ D.dom, ∀ u : H (3 + 0) (hdm 0), ∃ w : H (3 + 0) (hdm 0),
    Wm (p, qN δ h0 hmono 0 u) = qN δ h0 hmono 0 w ∧
    ∀ᵐ x ∂cyl, x.1 < 0 →
      (p.1 = 0 ∨ (-glLength p.1 < x.1 ∧ -(glLength p.1 / 2 + |τ| + 1) < x.1)) →
      (vl w) x = (vl u) (tr257_cylMap (D.Fm p) x)
  trP : ∀ p ∈ D.dom, ∀ f f' : ℝ × ℝ → ℝ, f =ᵐ[cyl] f' → ∀ᵐ x ∂cyl, 0 < x.1 →
    (p.1 = 0 ∨ (x.1 < glLength p.1 ∧ x.1 < glLength p.1 / 2 + |τ| + 1)) →
    f (tr257_cylMap (D.Fp p) x) = f' (tr257_cylMap (D.Fp p) x)
  trM : ∀ p ∈ D.dom, ∀ f f' : ℝ × ℝ → ℝ, f =ᵐ[cyl] f' → ∀ᵐ x ∂cyl, x.1 < 0 →
    (p.1 = 0 ∨ (-glLength p.1 < x.1 ∧ -(glLength p.1 / 2 + |τ| + 1) < x.1)) →
    f (tr257_cylMap (D.Fm p) x) = f' (tr257_cylMap (D.Fm p) x)

end Hyp

/-! ## 2. The maps -/

section Maps

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {τ : ℝ}

local notation "Ep" => scPair δ h0 hmono
local notation "Hp" => scHalfPos δ h0 hmono
local notation "Hn" => scHalfNeg δ h0 hmono
local notation "Q" => (ScBanach.prod (ScBanach.const (ℂ × W)) (scPair δ h0 hmono)) 0

variable (Wp : ((ScBanach.const (ℂ × W)).prod (scHalfPos δ h0 hmono)) 0 →
  (scHalfPos δ h0 hmono) 0)
variable (Wm : ((ScBanach.const (ℂ × W)).prod (scHalfNeg δ h0 hmono)) 0 →
  (scHalfNeg δ h0 hmono) 0)

/-- `w⁺ = W⁺(a, v, η⁺)` for `η = L'_{b(a,v)} ξ`. -/
def glue257_Wp (D : tr257_Data W) (q : Q) : Hp 0 :=
  Wp (q.1, em257_πp δ h0 hmono 0 (pull257_Lb δ h0 hmono hβ' D q))

/-- `w⁻ = W⁻(a, v, η⁻)` for `η = L'_{b(a,v)} ξ`. -/
def glue257_Wm (D : tr257_Data W) (q : Q) : Hn 0 :=
  Wm (q.1, em257_πn δ h0 hmono 0 (pull257_Lb δ h0 hmono hβ' D q))

/-- `(a, v, ξ) ↦ (a, (c, w⁺, w⁻))`. -/
def glue257_Y (D : tr257_Data W) (q : Q) : ((ScBanach.const ℂ).prod Ep) 0 :=
  (q.1.1, (q.2.1, glue257_Wp δ h0 hmono hβ' Wp D q, glue257_Wm δ h0 hmono hβ' Wm D q))

/-- `ζ = L_a(c, w⁺, w⁻)`, with the transition at `s = R(a)/2 + τ`. -/
def glue257_La (D : tr257_Data W) (τ : ℝ) (q : Q) : Ep 0 :=
  famMap (wide257_L δ h0 hmono hβ' (wide257_locG_shift hβ' τ))
    (glue257_Y δ h0 hmono hβ' Wp Wm D q)

/-- **The `+` pull-back** `ζ⁺`. -/
def glue257_Zp (D : tr257_Data W) (τ : ℝ) (q : Q) : Hp 0 :=
  em257_πp δ h0 hmono 0 (glue257_La δ h0 hmono hβ' Wp Wm D τ q)

/-- **The `-` pull-back** `ζ⁻`. -/
def glue257_Zm (D : tr257_Data W) (τ : ℝ) (q : Q) : Hn 0 :=
  em257_πn δ h0 hmono 0 (glue257_La δ h0 hmono hβ' Wp Wm D τ q)

variable {Wp Wm}

lemma glue257_isScSmooth_Wp (hW : glue257_HalfMaps δ h0 hmono D τ Wp Wm) :
    IsScSmooth (famDom Ep D.dom) (glue257_Wp δ h0 hmono hβ' Wp D) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  have hU' := isScDomain_famDom (X := Hp) D.isOpen_dom
  have h1 : IsScSmooth (famDom Ep D.dom) (Polyfold.scPair
      (ScBanach.prodFstOp (ScBanach.const (ℂ × W)) Ep 0)
      (em257_πp δ h0 hmono 0 ∘ pull257_Lb δ h0 hmono hβ' D)) :=
    IsScSmooth.scPair hU ((ScBanach.prodFstOp (ScBanach.const (ℂ × W)) Ep).isScSmooth hU)
      (IsScSmooth.comp hU (isScDomain_univ _)
        ((em257_πp δ h0 hmono).isScSmooth (isScDomain_univ _))
        (pull257_isScSmooth_Lb δ h0 hmono hβ' D) fun _ _ => trivial)
  exact IsScSmooth.comp hU hU' hW.smoothP h1 fun q hq => hq

lemma glue257_isScSmooth_Wm (hW : glue257_HalfMaps δ h0 hmono D τ Wp Wm) :
    IsScSmooth (famDom Ep D.dom) (glue257_Wm δ h0 hmono hβ' Wm D) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  have hU' := isScDomain_famDom (X := Hn) D.isOpen_dom
  have h1 : IsScSmooth (famDom Ep D.dom) (Polyfold.scPair
      (ScBanach.prodFstOp (ScBanach.const (ℂ × W)) Ep 0)
      (em257_πn δ h0 hmono 0 ∘ pull257_Lb δ h0 hmono hβ' D)) :=
    IsScSmooth.scPair hU ((ScBanach.prodFstOp (ScBanach.const (ℂ × W)) Ep).isScSmooth hU)
      (IsScSmooth.comp hU (isScDomain_univ _)
        ((em257_πn δ h0 hmono).isScSmooth (isScDomain_univ _))
        (pull257_isScSmooth_Lb δ h0 hmono hβ' D) fun _ _ => trivial)
  exact IsScSmooth.comp hU hU' hW.smoothM h1 fun q hq => hq

lemma glue257_isScSmooth_Y (hW : glue257_HalfMaps δ h0 hmono D τ Wp Wm) :
    IsScSmooth (famDom Ep D.dom) (glue257_Y δ h0 hmono hβ' Wp Wm D) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  exact IsScSmooth.scPair hU ((tr257_fstA δ h0 hmono).isScSmooth hU)
    (IsScSmooth.scPair hU ((em257_constOp δ h0 hmono).isScSmooth hU)
      (IsScSmooth.scPair hU (glue257_isScSmooth_Wp δ h0 hmono hβ' hW)
        (glue257_isScSmooth_Wm δ h0 hmono hβ' hW)))

lemma glue257_isScSmooth_La (hW : glue257_HalfMaps δ h0 hmono D τ Wp Wm) :
    IsScSmooth (famDom Ep D.dom) (glue257_La δ h0 hmono hβ' Wp Wm D τ) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  have hV : IsScDomain ((ScBanach.const ℂ).prod Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2} := by
    rw [← Glue249.famDom_ballπ_pair]
    exact isScDomain_famDom (isOpen_ballπ _)
  exact IsScSmooth.comp hU hV (wide257_isScSmooth_L δ h0 hmono hβ' (wide257_locG_shift hβ' τ))
    (glue257_isScSmooth_Y δ h0 hmono hβ' hW) fun q hq => tr257_lt_half (D := D) (p := q.1) hq

/-- **`ζ⁺` is sc-smooth** on `(D_ε × V) ⊕ E`. -/
theorem glue257_isScSmooth_Zp (hW : glue257_HalfMaps δ h0 hmono D τ Wp Wm) :
    IsScSmooth (famDom Ep D.dom) (glue257_Zp δ h0 hmono hβ' Wp Wm D τ) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  exact IsScSmooth.comp hU (isScDomain_univ _)
    ((em257_πp δ h0 hmono).isScSmooth (isScDomain_univ _))
    (glue257_isScSmooth_La δ h0 hmono hβ' hW) (fun _ _ => trivial)

/-- **`ζ⁻` is sc-smooth** on `(D_ε × V) ⊕ E`. -/
theorem glue257_isScSmooth_Zm (hW : glue257_HalfMaps δ h0 hmono D τ Wp Wm) :
    IsScSmooth (famDom Ep D.dom) (glue257_Zm δ h0 hmono hβ' Wp Wm D τ) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  exact IsScSmooth.comp hU (isScDomain_univ _)
    ((em257_πn δ h0 hmono).isScSmooth (isScDomain_univ _))
    (glue257_isScSmooth_La δ h0 hmono hβ' hW) (fun _ _ => trivial)

end Maps

/-! ## 3. The two pieces -/

section Points

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {τ : ℝ}
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono
local notation "Hp" => scHalfPos δ h0 hmono
local notation "Hn" => scHalfNeg δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

variable {Wp : ((ScBanach.const (ℂ × W)).prod (scHalfPos δ h0 hmono)) 0 →
  (scHalfPos δ h0 hmono) 0}
variable {Wm : ((ScBanach.const (ℂ × W)).prod (scHalfNeg δ h0 hmono)) 0 →
  (scHalfNeg δ h0 hmono) 0}

/-- **The `+` piece**: `c + w⁺ = ⊕'_b(ξ) ∘ φ` on `0 < s < min(R(a), R(a)/2 + τ + 1/2)`, for
`a ≠ 0`. -/
lemma glue257_ptP (hW : glue257_HalfMaps δ h0 hmono D τ Wp Wm)
    (hMid : wide257_Middle D τ) {p : ℂ × W} (hp : p ∈ D.dom) (ha : p.1 ≠ 0) {ξ : Ep 0}
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ξ.2.1) (hv : qN δ h0 hmono 0 v = ξ.2.2)
    {U : H (3 + 0) (hdm 0)}
    (hU : qZ δ h0 hmono (R := glLength (D.b p)) 0 U =
      (Phi δ h0 hmono hβ' (two_le_glLength (D.b_ne p hp ha) (D.b_lt p hp)) (glTwist (D.b p)) 0
        ξ).1)
    {w : H (3 + 0) (hdm 0)}
    (hw : ∀ᵐ x ∂cyl, 0 < x.1 →
      (p.1 = 0 ∨ (x.1 < glLength p.1 ∧ x.1 < glLength p.1 / 2 + |τ| + 1)) →
      (vl w) x = (vl pull257_uη δ h0 hmono hβ' (D.b p) u v) (tr257_cylMap (D.Fp p) x)) :
    ∀ᵐ x ∂cyl, 0 < x.1 → x.1 < glLength p.1 → x.1 < glLength p.1 / 2 + τ + 1 / 2 →
      ξ.1 + (vl w) x = (vl U) (tr257_cylMap (D.Fp p) x) := by
  have hA0 := pull257_glueP hβ' (D.b_ne p hp ha) (D.b_lt p hp) hu hv hU
  set f : ℝ × ℝ → ℝ := fun y => ξ.1 + (vl pull257_uη δ h0 hmono hβ' (D.b p) u v) y with hf
  set f' : ℝ × ℝ → ℝ := fun y =>
    if y.1 ∈ Ioo 0 (glLength (D.b p) / 2 + 1) then (vl U) y else f y with hf'
  have hff : f =ᵐ[cyl] f' := by
    filter_upwards [hA0] with y hy
    by_cases h : y.1 ∈ Ioo 0 (glLength (D.b p) / 2 + 1)
    · simp only [hf', if_pos h]
      exact hy h
    · simp only [hf', if_neg h]
  filter_upwards [hw, hW.trP p hp f f' hff] with x e1 e2 hx1 hxR hx2
  have hz : ((x.1 : ℂ) + x.2 * Complex.I) ∈ tr257_stripP p.1 :=
    ⟨by simpa using hx1, Or.inr (by simpa using hxR)⟩
  have hτ := le_abs_self τ
  have hwin : p.1 = 0 ∨ (x.1 < glLength p.1 ∧ x.1 < glLength p.1 / 2 + |τ| + 1) :=
    Or.inr ⟨hxR, by linarith⟩
  have hin : (tr257_cylMap (D.Fp p) x).1 ∈ Ioo 0 (glLength (D.b p) / 2 + 1) :=
    ⟨(D.Fp_maps p hp _ hz).1, (hMid p hp ha _ hz).1 (by simpa using hx2)⟩
  have e := e2 hx1 hwin
  simp only [hf', if_pos hin] at e
  rw [e1 hx1 hwin]
  exact e

/-- **The `-` piece**: `c + w⁻(s - R(a), t - ϑ(a)) = ⊕'_b(ξ) ∘ φ` on
`(R(a)/2 + τ - 1/2, R(a)) × S¹`, for `a ≠ 0`. -/
lemma glue257_ptM (hW : glue257_HalfMaps δ h0 hmono D τ Wp Wm)
    (hMid : wide257_Middle D τ) {p : ℂ × W} (hp : p ∈ D.dom) (ha : p.1 ≠ 0) {ξ : Ep 0}
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ξ.2.1) (hv : qN δ h0 hmono 0 v = ξ.2.2)
    {U : H (3 + 0) (hdm 0)}
    (hU : qZ δ h0 hmono (R := glLength (D.b p)) 0 U =
      (Phi δ h0 hmono hβ' (two_le_glLength (D.b_ne p hp ha) (D.b_lt p hp)) (glTwist (D.b p)) 0
        ξ).1)
    {w : H (3 + 0) (hdm 0)}
    (hw : ∀ᵐ x ∂cyl, x.1 < 0 →
      (p.1 = 0 ∨ (-glLength p.1 < x.1 ∧ -(glLength p.1 / 2 + |τ| + 1) < x.1)) →
      (vl w) x = (vl pull257_vη δ h0 hmono hβ' (D.b p) u v) (tr257_cylMap (D.Fm p) x)) :
    ∀ᵐ x ∂cyl, 0 < x.1 → glLength p.1 / 2 + τ - 1 / 2 < x.1 → x.1 < glLength p.1 →
      ξ.1 + (vl w) (shT (glLength p.1) (glTwist p.1) x) = (vl U) (tr257_cylMap (D.Fp p) x) := by
  have hb0 := D.b_ne p hp ha
  have hB0 := pull257_glueM hβ' hb0 (D.b_lt p hp) hu hv hU
  have hq1 := (measurePreserving_shT (-glLength (D.b p)) (-glTwist (D.b p))).quasiMeasurePreserving
  have hB2 : ∀ᵐ y ∂cyl, (shT (-glLength (D.b p)) (-glTwist (D.b p)) y).1 ∈
      Ioo (glLength (D.b p) / 2 - 1) (glLength (D.b p)) →
      ξ.1 + (vl (pull257_vη δ h0 hmono hβ' (D.b p) u v)) y =
        (vl U) (shT (-glLength (D.b p)) (-glTwist (D.b p)) y) := by
    filter_upwards [hq1.ae hB0, ae_snd_mem] with y h1 h2 hy
    have e := shT_shT (R := -glLength (D.b p)) (ϑ := -glTwist (D.b p)) h2
    rw [neg_neg, neg_neg] at e
    have := h1 hy
    rwa [e] at this
  set f : ℝ × ℝ → ℝ := fun y => ξ.1 + (vl pull257_vη δ h0 hmono hβ' (D.b p) u v) y with hf
  set f' : ℝ × ℝ → ℝ := fun y =>
    if (shT (-glLength (D.b p)) (-glTwist (D.b p)) y).1 ∈
      Ioo (glLength (D.b p) / 2 - 1) (glLength (D.b p))
    then (vl U) (shT (-glLength (D.b p)) (-glTwist (D.b p)) y) else f y with hf'
  have hff : f =ᵐ[cyl] f' := by
    filter_upwards [hB2] with y hy
    by_cases h : (shT (-glLength (D.b p)) (-glTwist (D.b p)) y).1 ∈
      Ioo (glLength (D.b p) / 2 - 1) (glLength (D.b p))
    · simp only [hf', if_pos h]
      exact hy h
    · simp only [hf', if_neg h]
  have hq2 := (measurePreserving_shT (glLength p.1) (glTwist p.1)).quasiMeasurePreserving
  filter_upwards [hq2.ae (hW.trM p hp f f' hff), hq2.ae hw] with x e1 e2 hx0 hx1 hx2
  have hz : ((x.1 : ℂ) + x.2 * Complex.I) ∈ tr257_stripP p.1 :=
    ⟨by simpa using hx0, Or.inr (by simpa using hx2)⟩
  have hx'1 : (shT (glLength p.1) (glTwist p.1) x).1 = x.1 - glLength p.1 := rfl
  have hτ := neg_abs_le τ
  have hneg : (shT (glLength p.1) (glTwist p.1) x).1 < 0 := by rw [hx'1]; linarith
  have hwin : p.1 = 0 ∨ (-glLength p.1 < (shT (glLength p.1) (glTwist p.1) x).1 ∧
      -(glLength p.1 / 2 + |τ| + 1) < (shT (glLength p.1) (glTwist p.1) x).1) :=
    Or.inr ⟨by rw [hx'1]; linarith, by rw [hx'1]; linarith⟩
  have hc := pull257_compat_cyl hp ha hz
  have hmaps := D.Fp_maps p hp _ hz
  have hin : (tr257_cylMap (D.Fp p) x).1 ∈ Ioo (glLength (D.b p) / 2 - 1) (glLength (D.b p)) := by
    refine ⟨(hMid p hp ha _ hz).2 (by simpa using hx1), ?_⟩
    rcases hmaps.2 with h | h
    · exact absurd h hb0
    · exact h
  have e := e1 hneg hwin
  simp only [hf', hc, if_pos hin] at e
  rw [e2 hneg hwin]
  exact e

end Points

/-! ## 4. The one-sided pull-backs -/

section Pull

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {τ : ℝ}

local notation "Ep" => scPair δ h0 hmono
local notation "Hp" => scHalfPos δ h0 hmono
local notation "Hn" => scHalfNeg δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

variable {Wp : ((ScBanach.const (ℂ × W)).prod (scHalfPos δ h0 hmono)) 0 →
  (scHalfPos δ h0 hmono) 0}
variable {Wm : ((ScBanach.const (ℂ × W)).prod (scHalfNeg δ h0 hmono)) 0 →
  (scHalfNeg δ h0 hmono) 0}

/-- The two pieces `w^±` on representatives. -/
lemma glue257_W_rep (hW : glue257_HalfMaps δ h0 hmono D τ Wp Wm)
    {q : ((ScBanach.const (ℂ × W)).prod Ep) 0}
    (hp : q.1 ∈ D.dom) (ha : q.1.1 ≠ 0) {u v : H (3 + 0) (hdm 0)}
    (hu : q.2.2.1 = qP δ h0 hmono 0 u) (hv : q.2.2.2 = qN δ h0 hmono 0 v) :
    ∃ w w' : H (3 + 0) (hdm 0),
      glue257_Wp δ h0 hmono hβ' Wp D q = qP δ h0 hmono 0 w ∧
      glue257_Wm δ h0 hmono hβ' Wm D q = qN δ h0 hmono 0 w' ∧
      (∀ᵐ x ∂cyl, 0 < x.1 →
        (q.1.1 = 0 ∨ (x.1 < glLength q.1.1 ∧ x.1 < glLength q.1.1 / 2 + |τ| + 1)) →
        (vl w) x = (vl (pull257_uη δ h0 hmono hβ' (D.b q.1) u v)) (tr257_cylMap (D.Fp q.1) x)) ∧
      (∀ᵐ x ∂cyl, x.1 < 0 →
        (q.1.1 = 0 ∨ (-glLength q.1.1 < x.1 ∧ -(glLength q.1.1 / 2 + |τ| + 1) < x.1)) →
        (vl w') x = (vl (pull257_vη δ h0 hmono hβ' (D.b q.1) u v))
          (tr257_cylMap (D.Fm q.1) x)) := by
  obtain ⟨w, hw1, hw2⟩ := hW.repP q.1 hp (pull257_uη δ h0 hmono hβ' (D.b q.1) u v)
  obtain ⟨w', hw1', hw2'⟩ := hW.repM q.1 hp (pull257_vη δ h0 hmono hβ' (D.b q.1) u v)
  refine ⟨w, w', ?_, ?_, hw2, hw2'⟩
  · change Wp (q.1, em257_πp δ h0 hmono 0 (pull257_Lb δ h0 hmono hβ' D q)) = _
    rw [pull257_Lb_fst δ h0 hmono hβ' hp ha hu hv]
    exact hw1
  · change Wm (q.1, em257_πn δ h0 hmono 0 (pull257_Lb δ h0 hmono hβ' D q)) = _
    rw [pull257_Lb_snd δ h0 hmono hβ' hp ha hu hv]
    exact hw1'

lemma glue257_La_eq (q : ((ScBanach.const (ℂ × W)).prod Ep) 0) :
    glue257_La δ h0 hmono hβ' Wp Wm D τ q =
      wide257_L δ h0 hmono hβ' (wide257_locG_shift hβ' τ) q.1.1 0
        (q.2.1, glue257_Wp δ h0 hmono hβ' Wp D q, glue257_Wm δ h0 hmono hβ' Wm D q) :=
  rfl

/-- **`ζ⁺` is a one-sided pull-back**: the hypothesis `em257_PullP` of
`memoir_theorem_2_57_of_pull` holds. -/
theorem glue257_pullP (hW : glue257_HalfMaps δ h0 hmono D τ Wp Wm) (hMid : wide257_Middle D τ) :
    em257_PullP δ h0 hmono hβ' D := by
  refine ⟨glue257_Zp δ h0 hmono hβ' Wp Wm D τ, glue257_isScSmooth_Zp δ h0 hmono hβ' hW,
    fun q hq => ?_⟩
  have hp : q.1 ∈ D.dom := hq
  obtain ⟨u, hu⟩ : ∃ u, qP δ h0 hmono 0 u = q.2.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨v, hv⟩ : ∃ v, qN δ h0 hmono 0 v = q.2.2.2 := Submodule.mkQ_surjective _ _
  unfold em257_PullCondP
  by_cases ha : q.1.1 = 0
  · rw [if_pos ha]
    intro u₀ u' hu₀ hu'
    obtain ⟨w, hw1, hw2⟩ := hW.repP q.1 hp u₀
    have hZ : glue257_Zp δ h0 hmono hβ' Wp Wm D τ q = qP δ h0 hmono 0 w := by
      have hΩ : q.1.1 ∉ omgA := fun h => h.1 ha
      change em257_πp δ h0 hmono 0 (glue257_La δ h0 hmono hβ' Wp Wm D τ q) = _
      rw [glue257_La_eq]
      erw [wide257_L_of_not δ h0 hmono hβ' _ hΩ]
      change Wp (q.1, em257_πp δ h0 hmono 0 (pull257_Lb δ h0 hmono hβ' D q)) = _
      rw [pull257_Lb_zero δ h0 hmono hβ' hp ha]
      change Wp (q.1, q.2.2.1) = _
      rw [← hu₀]
      exact hw1
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioi 0)
      (hI := measurableSet_Ioi) (m := 0) (hu'.trans hZ)
    filter_upwards [e, hw2] with x x1 x2 hx
    rw [x1 hx, x2 hx (Or.inl ha)]
  · have ha2 := tr257_lt_half hp
    have hb := D.b_ne q.1 hp ha
    have hb2 := D.b_lt q.1 hp
    rw [if_neg ha, dif_pos ⟨ha2, hb, hb2⟩]
    intro U u' hU hu'
    have hR4 := four_lt_glLength ha ha2
    have hΩ : q.1.1 ∈ omgA := ⟨ha, ha2⟩
    obtain ⟨w, w', hWp, hWm, hw2, hw2'⟩ :=
      glue257_W_rep δ h0 hmono hβ' hW hp ha hu.symm hv.symm
    have hZ : glue257_Zp δ h0 hmono hβ' Wp Wm D τ q =
        qP δ h0 hmono 0 (w + (-1 : ℝ) •
          wide257_SP hβ' (wide257_locG_shift hβ' τ) lA lB (3 + 0) (hdm 0) (cc q.1.1) w +
          wide257_SP hβ' (wide257_locG_shift hβ' τ) lA lC (3 + 0) (hdm 0) (cc q.1.1) w') := by
      change (glue257_La δ h0 hmono hβ' Wp Wm D τ q).2.1 = _
      rw [glue257_La_eq, hWp, hWm]
      exact wide257_L_fstH δ h0 hmono hβ' _ hΩ q.2.1 w w'
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioi 0)
      (hI := measurableSet_Ioi) (m := 0) (hu'.trans hZ)
    filter_upwards [e, wide257_val_wP δ h0 hmono hβ' (wide257_locG_shift hβ' τ) q.1.1 w w',
      glue257_ptP hβ' hW hMid hp ha hu hv hU hw2,
      glue257_ptM hβ' hW hMid hp ha hu hv hU hw2'] with x x1 x2 x3 x4 hx
    rw [x1 hx.1, x2, wide257_Gp_of_le hβ' τ (by linarith [hx.2])]
    by_cases h1 : x.1 < glLength q.1.1 / 2 + τ + 1 / 2
    · by_cases h2 : glLength q.1.1 / 2 + τ - 1 / 2 < x.1
      · have A := x3 hx.1 (by linarith [hx.2]) h1
        have B := x4 hx.1 h2 (by linarith [hx.2])
        linear_combination pull257_χ β' (x.1 - glLength q.1.1 / 2 - τ) * A +
          (1 - pull257_χ β' (x.1 - glLength q.1.1 / 2 - τ)) * B
      · rw [pull257_χ_one hβ' (by linarith)]
        linear_combination x3 hx.1 (by linarith [hx.2]) h1
    · rw [pull257_χ_zero hβ' (by linarith)]
      linear_combination x4 hx.1 (by linarith) (by linarith [hx.2])

/-- **`ζ⁻` is a one-sided pull-back** on the window `(R(a)/2 - 1, R(a))`. -/
theorem glue257_pullM (hW : glue257_HalfMaps δ h0 hmono D τ Wp Wm) (hMid : wide257_Middle D τ) :
    em257_PullM δ h0 hmono hβ' D := by
  refine ⟨glue257_Zm δ h0 hmono hβ' Wp Wm D τ, glue257_isScSmooth_Zm δ h0 hmono hβ' hW,
    fun q hq => ?_⟩
  have hp : q.1 ∈ D.dom := hq
  obtain ⟨u, hu⟩ : ∃ u, qP δ h0 hmono 0 u = q.2.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨v, hv⟩ : ∃ v, qN δ h0 hmono 0 v = q.2.2.2 := Submodule.mkQ_surjective _ _
  unfold em257_PullCondM
  by_cases ha : q.1.1 = 0
  · rw [if_pos ha]
    intro v₀ v' hv₀ hv'
    obtain ⟨w, hw1, hw2⟩ := hW.repM q.1 hp v₀
    have hZ : glue257_Zm δ h0 hmono hβ' Wp Wm D τ q = qN δ h0 hmono 0 w := by
      have hΩ : q.1.1 ∉ omgA := fun h => h.1 ha
      change em257_πn δ h0 hmono 0 (glue257_La δ h0 hmono hβ' Wp Wm D τ q) = _
      rw [glue257_La_eq]
      erw [wide257_L_of_not δ h0 hmono hβ' _ hΩ]
      change Wm (q.1, em257_πn δ h0 hmono 0 (pull257_Lb δ h0 hmono hβ' D q)) = _
      rw [pull257_Lb_zero δ h0 hmono hβ' hp ha]
      change Wm (q.1, q.2.2.2) = _
      rw [← hv₀]
      exact hw1
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Iio 0)
      (hI := measurableSet_Iio) (m := 0) (hv'.trans hZ)
    filter_upwards [e, hw2] with x x1 x2 hx
    rw [x1 hx, x2 hx (Or.inl ha)]
  · have ha2 := tr257_lt_half hp
    have hb := D.b_ne q.1 hp ha
    have hb2 := D.b_lt q.1 hp
    rw [if_neg ha, dif_pos ⟨ha2, hb, hb2⟩]
    intro U v' hU hv'
    have hR4 := four_lt_glLength ha ha2
    have hΩ : q.1.1 ∈ omgA := ⟨ha, ha2⟩
    obtain ⟨w, w', hWp, hWm, hw2, hw2'⟩ :=
      glue257_W_rep δ h0 hmono hβ' hW hp ha hu.symm hv.symm
    have hZ : glue257_Zm δ h0 hmono hβ' Wp Wm D τ q =
        qN δ h0 hmono 0 (w' + (-1 : ℝ) •
          wide257_SM hβ' (wide257_locG_shift hβ' τ) lD lC (3 + 0) (hdm 0) (cc q.1.1) w' +
          wide257_SM hβ' (wide257_locG_shift hβ' τ) lD lB (3 + 0) (hdm 0) (cc q.1.1) w) := by
      change (glue257_La δ h0 hmono hβ' Wp Wm D τ q).2.2 = _
      rw [glue257_La_eq, hWp, hWm]
      exact wide257_L_sndH δ h0 hmono hβ' _ hΩ q.2.1 w w'
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Iio 0)
      (hI := measurableSet_Iio) (m := 0) (hv'.trans hZ)
    have hq := (measurePreserving_shT (glLength q.1.1) (glTwist q.1.1)).quasiMeasurePreserving
    filter_upwards [hq.ae e,
      hq.ae (wide257_val_wM δ h0 hmono hβ' (wide257_locG_shift hβ' τ) q.1.1 w w'), ae_snd_mem,
      glue257_ptP hβ' hW hMid hp ha hu hv hU hw2,
      glue257_ptM hβ' hW hMid hp ha hu hv hU hw2'] with x x1 x2 x0 x3 x4 hx
    have hy1 : (shT (glLength q.1.1) (glTwist q.1.1) x).1 = x.1 - glLength q.1.1 := rfl
    rw [x1 (by rw [hy1, mem_Iio]; linarith [hx.2]), x2, shT_shT x0, hy1,
      wide257_Gm_of_ge hβ' τ (by linarith [hx.1])]
    have hs : x.1 - glLength q.1.1 + glLength q.1.1 / 2 = x.1 - glLength q.1.1 / 2 := by ring
    rw [hs]
    by_cases h1 : x.1 < glLength q.1.1 / 2 + τ + 1 / 2
    · by_cases h2 : glLength q.1.1 / 2 + τ - 1 / 2 < x.1
      · have A := x3 (by linarith [hx.1]) hx.2 h1
        have B := x4 (by linarith [hx.1]) h2 hx.2
        linear_combination pull257_χ β' (x.1 - glLength q.1.1 / 2 - τ) * A +
          (1 - pull257_χ β' (x.1 - glLength q.1.1 / 2 - τ)) * B
      · rw [pull257_χ_one hβ' (by linarith)]
        linear_combination x3 (by linarith [hx.1]) hx.2 h1
    · rw [pull257_χ_zero hβ' (by linarith)]
      linear_combination x4 (by linarith [hx.1]) (by linarith) hx.2

/-- **Theorem 2.57 for families with two half-plane maps** (HWZ, *Applications of Polyfold
Theory I*, Theorem 2.57, `h = 0`): for a family `D` with maps `W^±` as in
`glue257_HalfMaps D τ` and the condition `wide257_Middle D τ` for some `τ ∈ ℝ`, the transition map
is sc-smooth. -/
theorem memoir_theorem_2_57_of_halfMaps {β : ℝ → ℝ} (hβ : IsCutoff β) (hδ : 0 < δ 0)
    (hW : glue257_HalfMaps δ h0 hmono D τ Wp Wm) (hMid : wide257_Middle D τ) :
    MemoirTheorem257 δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_of_pull δ h0 hmono hβ hβ' hδ (glue257_pullP δ h0 hmono hβ' hW hMid)
    (glue257_pullM δ h0 hmono hβ' hW hMid)

end Pull

end Trans257

end GWMemoir.Neck
