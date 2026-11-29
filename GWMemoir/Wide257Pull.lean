import GWMemoir.Wide257Loc
import GWMemoir.Pull257Pull

/-!
# Theorem 2.57: the one-sided pull-backs with the transition placed anywhere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
and Appendix 5.1: the maps (M3), (M4) and Theorem 5.1.

`GWMemoir.Neck.Trans257.memoir_theorem_2_57_of_lifts` glues the two pieces `w^±` with the
cut-off `χ(s - R(a)/2)`, centred at the middle circle of the `a`-neck, and so needs
`pull257_Middle`: `φ` moves that circle by less than `1/2` from the middle circle of the `b`-neck.
Here the two pieces are glued with `χ(s - R(a)/2 - τ)` for a shift `τ ∈ ℝ`
(`GWMemoir.Neck.Trans257.wide257_L` with `wide257_locG_shift`), so the condition becomes
`wide257_Middle D τ`: `φ` maps the circle `s = R(a)/2 + τ` to within `1/2` of the middle circle
of the `b`-neck.  For `φ = id + d + r` that circle is moved to about
`R(b)/2 + (Re d⁺ + Re d⁻)/2 + τ`, so a suitable `τ` exists whenever `Re d⁺ + Re d⁻` varies by
at most `1` over the parameters, whatever its value (`GWMemoir.Wide257Norm`).

**The lifts** (`wide257_Lifts`).  The `+` piece is used on `0 < s < R(a)/2 + τ + 1/2` and the
`-` piece on `R(a)/2 + τ - 1/2 < s < R(a)`, so the lifts `ψ^±` must agree with `φ^±` on the parts
`0 < s < min(R(a), R(a)/2 + |τ| + 1)` and `max(-R(a), -(R(a)/2 + |τ| + 1)) < s' < 0` of the
necks.  They are in particular lifts in the sense of `pull257_Lifts` (`wide257_Lifts.toPull`), so
the pieces `w^±` are those of `GWMemoir.Pull257Pull`.

## Main results

* `wide257_Lifts`, `wide257_Middle`: the hypotheses (named propositions about the data).
* `wide257_isScSmooth_Zp`, `wide257_isScSmooth_Zm`: the maps `ζ^±` are sc-smooth.
* **`wide257_pullP`, `wide257_pullM`**: they are one-sided pull-backs.
* **`memoir_theorem_2_57_of_wideLifts`**: Theorem 2.57 for every family with such lifts and the
  condition `wide257_Middle D τ` for some `τ`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

open Glue249

/-! ## 1. The hypotheses -/

section Hyp

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Lifts of the embeddings to the whole cylinder** with the hypotheses of Theorem 5.1, agreeing
with `φ^±` on `0 < s < min(R(a), R(a)/2 + |τ| + 1)` and on
`max(-R(a), -(R(a)/2 + |τ| + 1)) < s' < 0` (all of `ℝ^±` for `a = 0`). -/
structure wide257_Lifts (D : tr257_Data W) (τ : ℝ) (Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ) :
    Prop where
  pos : GWMemoir.Comp51.c51_PosHyp D.dom Ψp
  neg : GWMemoir.Comp51.pull257_NegHyp D.dom Ψm
  eqP : ∀ p ∈ D.dom, ∀ x : ℝ × ℝ, 0 < x.1 →
    (p.1 = 0 ∨ (x.1 < glLength p.1 ∧ x.1 < glLength p.1 / 2 + |τ| + 1)) →
    Ψp (p, x) = ((D.Fp p (x.1 + x.2 * Complex.I)).re, (D.Fp p (x.1 + x.2 * Complex.I)).im)
  eqM : ∀ p ∈ D.dom, ∀ x : ℝ × ℝ, x.1 < 0 →
    (p.1 = 0 ∨ (-glLength p.1 < x.1 ∧ -(glLength p.1 / 2 + |τ| + 1) < x.1)) →
    Ψm (p, x) = ((D.Fm p (x.1 + x.2 * Complex.I)).re, (D.Fm p (x.1 + x.2 * Complex.I)).im)

/-- **The condition on the circle `s = R(a)/2 + τ`**: for `a ≠ 0`, `φ_(a,v)` maps
`s < R(a)/2 + τ + 1/2` into `s < R(b)/2 + 1` and `s > R(a)/2 + τ - 1/2` into `s > R(b)/2 - 1`. -/
def wide257_Middle (D : tr257_Data W) (τ : ℝ) : Prop :=
  ∀ p ∈ D.dom, p.1 ≠ 0 → ∀ z ∈ tr257_stripP p.1,
    (z.re < glLength p.1 / 2 + τ + 1 / 2 → (D.Fp p z).re < glLength (D.b p) / 2 + 1) ∧
    (glLength p.1 / 2 + τ - 1 / 2 < z.re → glLength (D.b p) / 2 - 1 < (D.Fp p z).re)

/-- For `τ = 0` the condition is `pull257_Middle`. -/
lemma wide257_middle_zero_iff (D : tr257_Data W) : wide257_Middle D 0 ↔ pull257_Middle D := by
  simp only [wide257_Middle, pull257_Middle, add_zero]

/-- Wide lifts are lifts in the sense of `pull257_Lifts`. -/
lemma wide257_Lifts.toPull {D : tr257_Data W} {τ : ℝ} {Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ}
    (hL : wide257_Lifts D τ Ψp Ψm) : pull257_Lifts D Ψp Ψm where
  pos := hL.pos
  neg := hL.neg
  eqP p hp x hx h := by
    refine hL.eqP p hp x hx ?_
    rcases h with h | h
    · exact Or.inl h
    · by_cases ha : p.1 = 0
      · exact Or.inl ha
      · have := four_lt_glLength ha (tr257_lt_half hp)
        have := abs_nonneg τ
        exact Or.inr ⟨by linarith, by linarith⟩
  eqM p hp x hx h := by
    refine hL.eqM p hp x hx ?_
    rcases h with h | h
    · exact Or.inl h
    · by_cases ha : p.1 = 0
      · exact Or.inl ha
      · have := four_lt_glLength ha (tr257_lt_half hp)
        have := abs_nonneg τ
        exact Or.inr ⟨by linarith, by linarith⟩

end Hyp

/-! ## 2. The maps -/

section Maps

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {τ : ℝ} {Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ}

local notation "Ep" => scPair δ h0 hmono
local notation "Hp" => scHalfPos δ h0 hmono
local notation "Hn" => scHalfNeg δ h0 hmono
local notation "Q" => (ScBanach.prod (ScBanach.const (ℂ × W)) (scPair δ h0 hmono)) 0

/-- `ζ = L_a(c, w⁺, w⁻)`, the localized gluing on the `a`-neck with the transition at
`s = R(a)/2 + τ`. -/
def wide257_La (hL : wide257_Lifts D τ Ψp Ψm) (q : Q) : Ep 0 :=
  famMap (wide257_L δ h0 hmono hβ' (wide257_locG_shift hβ' τ))
    (pull257_Y δ h0 hmono hβ' hL.toPull q)

/-- **The `+` pull-back** `ζ⁺`. -/
def wide257_Zp (hL : wide257_Lifts D τ Ψp Ψm) (q : Q) : Hp 0 :=
  em257_πp δ h0 hmono 0 (wide257_La δ h0 hmono hβ' hL q)

/-- **The `-` pull-back** `ζ⁻`. -/
def wide257_Zm (hL : wide257_Lifts D τ Ψp Ψm) (q : Q) : Hn 0 :=
  em257_πn δ h0 hmono 0 (wide257_La δ h0 hmono hβ' hL q)

lemma wide257_isScSmooth_La (hL : wide257_Lifts D τ Ψp Ψm) :
    IsScSmooth (famDom Ep D.dom) (wide257_La δ h0 hmono hβ' hL) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  have hV : IsScDomain ((ScBanach.const ℂ).prod Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2} := by
    rw [← Glue249.famDom_ballπ_pair]
    exact isScDomain_famDom (isOpen_ballπ _)
  exact IsScSmooth.comp hU hV (wide257_isScSmooth_L δ h0 hmono hβ' (wide257_locG_shift hβ' τ))
    (pull257_isScSmooth_Y δ h0 hmono hβ' hL.toPull) fun q hq => tr257_lt_half (D := D) (p := q.1) hq

/-- **`ζ⁺` is sc-smooth** on `(D_ε × V) ⊕ E`. -/
theorem wide257_isScSmooth_Zp (hL : wide257_Lifts D τ Ψp Ψm) :
    IsScSmooth (famDom Ep D.dom) (wide257_Zp δ h0 hmono hβ' hL) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  exact IsScSmooth.comp hU (isScDomain_univ _)
    ((em257_πp δ h0 hmono).isScSmooth (isScDomain_univ _))
    (wide257_isScSmooth_La δ h0 hmono hβ' hL) (fun _ _ => trivial)

/-- **`ζ⁻` is sc-smooth** on `(D_ε × V) ⊕ E`. -/
theorem wide257_isScSmooth_Zm (hL : wide257_Lifts D τ Ψp Ψm) :
    IsScSmooth (famDom Ep D.dom) (wide257_Zm δ h0 hmono hβ' hL) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  exact IsScSmooth.comp hU (isScDomain_univ _)
    ((em257_πn δ h0 hmono).isScSmooth (isScDomain_univ _))
    (wide257_isScSmooth_La δ h0 hmono hβ' hL) (fun _ _ => trivial)

end Maps

/-! ## 3. The two pieces -/

section Points

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {τ : ℝ}
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The `+` piece**: `c + w⁺ = ⊕'_b(ξ) ∘ φ` on `0 < s < min(R(a), R(a)/2 + τ + 1/2)`, for
`a ≠ 0`. -/
lemma wide257_ptP {Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ} (hL : wide257_Lifts D τ Ψp Ψm)
    (hMid : wide257_Middle D τ) {p : ℂ × W} (hp : p ∈ D.dom) (ha : p.1 ≠ 0) {ξ : Ep 0}
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ξ.2.1) (hv : qN δ h0 hmono 0 v = ξ.2.2)
    {U : H (3 + 0) (hdm 0)}
    (hU : qZ δ h0 hmono (R := glLength (D.b p)) 0 U =
      (Phi δ h0 hmono hβ' (two_le_glLength (D.b_ne p hp ha) (D.b_lt p hp)) (glTwist (D.b p)) 0
        ξ).1)
    {w : H (3 + 0) (hdm 0)}
    (hw : (vl w) =ᵐ[cyl] fun x => (vl pull257_uη δ h0 hmono hβ' (D.b p) u v)
      (GWMemoir.Comp51.c51_bar (fun y => Ψp (p, y)) x)) :
    ∀ᵐ x ∂cyl, 0 < x.1 → x.1 < glLength p.1 → x.1 < glLength p.1 / 2 + τ + 1 / 2 →
      ξ.1 + (vl w) x = (vl U) (tr257_cylMap (D.Fp p) x) := by
  have hA0 := pull257_glueP hβ' (D.b_ne p hp ha) (D.b_lt p hp) hu hv hU
  obtain ⟨c, M, hψ⟩ := hL.pos.hyp.cond hp
  filter_upwards [hw, (GWMemoir.Comp51.c51_quasi hψ).ae hA0] with x e1 e2 hx1 hxR hx2
  have hz : ((x.1 : ℂ) + x.2 * Complex.I) ∈ tr257_stripP p.1 :=
    ⟨by simpa using hx1, Or.inr (by simpa using hxR)⟩
  have hτ := le_abs_self τ
  have hbar : GWMemoir.Comp51.c51_bar (fun y => Ψp (p, y)) x = tr257_cylMap (D.Fp p) x := by
    simp only [GWMemoir.Comp51.c51_bar, GWMemoir.Comp51.c51_w,
      hL.eqP p hp x hx1 (Or.inr ⟨hxR, by linarith⟩), tr257_cylMap]
  rw [e1, ← hbar]
  refine e2 ?_
  rw [hbar]
  exact ⟨(D.Fp_maps p hp _ hz).1, (hMid p hp ha _ hz).1 (by simpa using hx2)⟩

/-- **The `-` piece**: `c + w⁻(s - R(a), t - ϑ(a)) = ⊕'_b(ξ) ∘ φ` on
`(R(a)/2 + τ - 1/2, R(a)) × S¹`, for `a ≠ 0`. -/
lemma wide257_ptM {Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ} (hL : wide257_Lifts D τ Ψp Ψm)
    (hMid : wide257_Middle D τ) {p : ℂ × W} (hp : p ∈ D.dom) (ha : p.1 ≠ 0) {ξ : Ep 0}
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ξ.2.1) (hv : qN δ h0 hmono 0 v = ξ.2.2)
    {U : H (3 + 0) (hdm 0)}
    (hU : qZ δ h0 hmono (R := glLength (D.b p)) 0 U =
      (Phi δ h0 hmono hβ' (two_le_glLength (D.b_ne p hp ha) (D.b_lt p hp)) (glTwist (D.b p)) 0
        ξ).1)
    {w : H (3 + 0) (hdm 0)}
    (hw : (vl w) =ᵐ[cyl] fun x => (vl pull257_vη δ h0 hmono hβ' (D.b p) u v)
      (GWMemoir.Comp51.c51_bar (fun y => Ψm (p, y)) x)) :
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
  obtain ⟨c, M, hψ⟩ := hL.neg.hyp.cond hp
  have hq2 := (measurePreserving_shT (glLength p.1) (glTwist p.1)).quasiMeasurePreserving
  filter_upwards [hq2.ae ((GWMemoir.Comp51.c51_quasi hψ).ae hB2), hq2.ae hw]
    with x e1 e2 hx0 hx1 hx2
  have hz : ((x.1 : ℂ) + x.2 * Complex.I) ∈ tr257_stripP p.1 :=
    ⟨by simpa using hx0, Or.inr (by simpa using hx2)⟩
  have hx'1 : (shT (glLength p.1) (glTwist p.1) x).1 = x.1 - glLength p.1 := rfl
  have hτ := neg_abs_le τ
  have hbar : GWMemoir.Comp51.c51_bar (fun y => Ψm (p, y)) (shT (glLength p.1) (glTwist p.1) x) =
      tr257_cylMap (D.Fm p) (shT (glLength p.1) (glTwist p.1) x) := by
    simp only [GWMemoir.Comp51.c51_bar, GWMemoir.Comp51.c51_w,
      hL.eqM p hp _ (by rw [hx'1]; linarith)
        (Or.inr ⟨by rw [hx'1]; linarith, by rw [hx'1]; linarith⟩), tr257_cylMap]
  have hc := pull257_compat_cyl hp ha hz
  rw [hbar, hc] at e1
  rw [e2, hbar]
  refine e1 ?_
  have hmaps := D.Fp_maps p hp _ hz
  refine ⟨(hMid p hp ha _ hz).2 (by simpa using hx1), ?_⟩
  rcases hmaps.2 with h | h
  · exact absurd h hb0
  · exact h

end Points

/-! ## 4. The one-sided pull-backs -/

section Pull

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {τ : ℝ} {Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ}

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

lemma wide257_La_eq (hL : wide257_Lifts D τ Ψp Ψm) (q : ((ScBanach.const (ℂ × W)).prod Ep) 0) :
    wide257_La δ h0 hmono hβ' hL q =
      wide257_L δ h0 hmono hβ' (wide257_locG_shift hβ' τ) q.1.1 0
        (q.2.1, pull257_Wp δ h0 hmono hβ' hL.toPull q, pull257_Wm δ h0 hmono hβ' hL.toPull q) :=
  rfl

/-- **`ζ⁺` is a one-sided pull-back**: the hypothesis `em257_PullP` of
`memoir_theorem_2_57_of_pull` holds. -/
theorem wide257_pullP (hL : wide257_Lifts D τ Ψp Ψm) (hMid : wide257_Middle D τ) :
    em257_PullP δ h0 hmono hβ' D := by
  refine ⟨wide257_Zp δ h0 hmono hβ' hL, wide257_isScSmooth_Zp δ h0 hmono hβ' hL, fun q hq => ?_⟩
  have hp : q.1 ∈ D.dom := hq
  obtain ⟨u, hu⟩ : ∃ u, qP δ h0 hmono 0 u = q.2.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨v, hv⟩ : ∃ v, qN δ h0 hmono 0 v = q.2.2.2 := Submodule.mkQ_surjective _ _
  unfold em257_PullCondP
  by_cases ha : q.1.1 = 0
  · rw [if_pos ha]
    intro u₀ u' hu₀ hu'
    obtain ⟨w, hw1, hw2⟩ := (GWMemoir.Comp51.memoir_theorem_5_1 3 δ h0 hmono hL.pos).2 q.1 hp u₀
    have hZ : wide257_Zp δ h0 hmono hβ' hL q = qP δ h0 hmono 0 w := by
      have hΩ : q.1.1 ∉ omgA := fun h => h.1 ha
      change em257_πp δ h0 hmono 0 (wide257_La δ h0 hmono hβ' hL q) = _
      rw [wide257_La_eq]
      erw [wide257_L_of_not δ h0 hmono hβ' _ hΩ]
      change GWMemoir.Comp51.c51_Φpos 3 δ h0 hmono hL.pos (q.1, em257_πp δ h0 hmono 0
        (pull257_Lb δ h0 hmono hβ' D q)) = _
      rw [pull257_Lb_zero δ h0 hmono hβ' hp ha]
      change GWMemoir.Comp51.c51_Φpos 3 δ h0 hmono hL.pos (q.1, q.2.2.1) = _
      rw [← hu₀]
      exact hw1
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioi 0)
      (hI := measurableSet_Ioi) (m := 0) (hu'.trans hZ)
    filter_upwards [e, hw2] with x x1 x2 hx
    rw [x1 hx, x2]
    congr 1
    simp only [GWMemoir.Comp51.c51_bar, GWMemoir.Comp51.c51_w,
      hL.eqP q.1 hp x hx (Or.inl ha), tr257_cylMap]
  · have ha2 := tr257_lt_half hp
    have hb := D.b_ne q.1 hp ha
    have hb2 := D.b_lt q.1 hp
    rw [if_neg ha, dif_pos ⟨ha2, hb, hb2⟩]
    intro U u' hU hu'
    have hR4 := four_lt_glLength ha ha2
    have hΩ : q.1.1 ∈ omgA := ⟨ha, ha2⟩
    obtain ⟨w, w', hWp, hWm, hw2, hw2'⟩ :=
      pull257_W_rep δ h0 hmono hβ' hL.toPull hp ha hu.symm hv.symm
    have hZ : wide257_Zp δ h0 hmono hβ' hL q =
        qP δ h0 hmono 0 (w + (-1 : ℝ) •
          wide257_SP hβ' (wide257_locG_shift hβ' τ) lA lB (3 + 0) (hdm 0) (cc q.1.1) w +
          wide257_SP hβ' (wide257_locG_shift hβ' τ) lA lC (3 + 0) (hdm 0) (cc q.1.1) w') := by
      change (wide257_La δ h0 hmono hβ' hL q).2.1 = _
      rw [wide257_La_eq, hWp, hWm]
      exact wide257_L_fstH δ h0 hmono hβ' _ hΩ q.2.1 w w'
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioi 0)
      (hI := measurableSet_Ioi) (m := 0) (hu'.trans hZ)
    filter_upwards [e, wide257_val_wP δ h0 hmono hβ' (wide257_locG_shift hβ' τ) q.1.1 w w',
      wide257_ptP hβ' hL hMid hp ha hu hv hU hw2,
      wide257_ptM hβ' hL hMid hp ha hu hv hU hw2'] with x x1 x2 x3 x4 hx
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
theorem wide257_pullM (hL : wide257_Lifts D τ Ψp Ψm) (hMid : wide257_Middle D τ) :
    em257_PullM δ h0 hmono hβ' D := by
  refine ⟨wide257_Zm δ h0 hmono hβ' hL, wide257_isScSmooth_Zm δ h0 hmono hβ' hL, fun q hq => ?_⟩
  have hp : q.1 ∈ D.dom := hq
  obtain ⟨u, hu⟩ : ∃ u, qP δ h0 hmono 0 u = q.2.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨v, hv⟩ : ∃ v, qN δ h0 hmono 0 v = q.2.2.2 := Submodule.mkQ_surjective _ _
  unfold em257_PullCondM
  by_cases ha : q.1.1 = 0
  · rw [if_pos ha]
    intro v₀ v' hv₀ hv'
    obtain ⟨w, hw1, hw2⟩ :=
      (GWMemoir.Comp51.pull257_theorem_5_1_neg 3 δ h0 hmono hL.neg).2 q.1 hp v₀
    have hZ : wide257_Zm δ h0 hmono hβ' hL q = qN δ h0 hmono 0 w := by
      have hΩ : q.1.1 ∉ omgA := fun h => h.1 ha
      change em257_πn δ h0 hmono 0 (wide257_La δ h0 hmono hβ' hL q) = _
      rw [wide257_La_eq]
      erw [wide257_L_of_not δ h0 hmono hβ' _ hΩ]
      change GWMemoir.Comp51.pull257_Φneg 3 δ h0 hmono hL.neg (q.1, em257_πn δ h0 hmono 0
        (pull257_Lb δ h0 hmono hβ' D q)) = _
      rw [pull257_Lb_zero δ h0 hmono hβ' hp ha]
      change GWMemoir.Comp51.pull257_Φneg 3 δ h0 hmono hL.neg (q.1, q.2.2.2) = _
      rw [← hv₀]
      exact hw1
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Iio 0)
      (hI := measurableSet_Iio) (m := 0) (hv'.trans hZ)
    filter_upwards [e, hw2] with x x1 x2 hx
    rw [x1 hx, x2]
    congr 1
    simp only [GWMemoir.Comp51.c51_bar, GWMemoir.Comp51.c51_w,
      hL.eqM q.1 hp x hx (Or.inl ha), tr257_cylMap]
  · have ha2 := tr257_lt_half hp
    have hb := D.b_ne q.1 hp ha
    have hb2 := D.b_lt q.1 hp
    rw [if_neg ha, dif_pos ⟨ha2, hb, hb2⟩]
    intro U v' hU hv'
    have hR4 := four_lt_glLength ha ha2
    have hΩ : q.1.1 ∈ omgA := ⟨ha, ha2⟩
    obtain ⟨w, w', hWp, hWm, hw2, hw2'⟩ :=
      pull257_W_rep δ h0 hmono hβ' hL.toPull hp ha hu.symm hv.symm
    have hZ : wide257_Zm δ h0 hmono hβ' hL q =
        qN δ h0 hmono 0 (w' + (-1 : ℝ) •
          wide257_SM hβ' (wide257_locG_shift hβ' τ) lD lC (3 + 0) (hdm 0) (cc q.1.1) w' +
          wide257_SM hβ' (wide257_locG_shift hβ' τ) lD lB (3 + 0) (hdm 0) (cc q.1.1) w) := by
      change (wide257_La δ h0 hmono hβ' hL q).2.2 = _
      rw [wide257_La_eq, hWp, hWm]
      exact wide257_L_sndH δ h0 hmono hβ' _ hΩ q.2.1 w w'
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Iio 0)
      (hI := measurableSet_Iio) (m := 0) (hv'.trans hZ)
    have hq := (measurePreserving_shT (glLength q.1.1) (glTwist q.1.1)).quasiMeasurePreserving
    filter_upwards [hq.ae e,
      hq.ae (wide257_val_wM δ h0 hmono hβ' (wide257_locG_shift hβ' τ) q.1.1 w w'), ae_snd_mem,
      wide257_ptP hβ' hL hMid hp ha hu hv hU hw2,
      wide257_ptM hβ' hL hMid hp ha hu hv hU hw2'] with x x1 x2 x0 x3 x4 hx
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

/-- **Theorem 2.57 for families with wide lifts** (HWZ, *Applications of Polyfold Theory I*,
Theorem 2.57, `h = 0`): for a family `D` with lifts `Ψ^±` of `φ^±` on the windows of
`wide257_Lifts D τ` and the condition `wide257_Middle D τ` for some `τ ∈ ℝ`, the transition map is
sc-smooth. -/
theorem memoir_theorem_2_57_of_wideLifts {β : ℝ → ℝ} (hβ : IsCutoff β) (hδ : 0 < δ 0)
    (hL : wide257_Lifts D τ Ψp Ψm) (hMid : wide257_Middle D τ) :
    MemoirTheorem257 δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_of_pull δ h0 hmono hβ hβ' hδ (wide257_pullP δ h0 hmono hβ' hL hMid)
    (wide257_pullM δ h0 hmono hβ' hL hMid)

end Pull

end Trans257

end GWMemoir.Neck
