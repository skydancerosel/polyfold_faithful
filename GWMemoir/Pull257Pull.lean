import GWMemoir.Pull257Neg
import GWMemoir.Pull257Loc

/-!
# Theorem 2.57: the one-sided pull-backs for families with corrections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
and Appendix 5.1 (pp. 135–147): formula (5.3), the maps (M3) = A4 ∘ A3 ∘ A2 ∘ A1 and
(M4) = B4 ∘ B3 ∘ B2 ∘ B1, and Theorem 5.1.

`GWMemoir.Neck.Trans257.memoir_theorem_2_57_of_pull` reduces Theorem 2.57 to the one-sided
pull-backs `em257_PullP`, `em257_PullM`: sc-smooth maps `(a, v, ξ) ↦ ζ^±` with
`c + ζ⁺ = ⊕'_b(ξ) ∘ φ` on `(0, R(a)/2 + 1) × S¹` and `c + ζ⁻(s - R, t - ϑ) = ⊕'_b(ξ) ∘ φ` on
`(R(a)/2 - 1, R(a)) × S¹` (`a ≠ 0`), and `ζ^± = ξ^± ∘ φ^±` for `a = 0`.  This file constructs
them for families whose maps `φ^±` are not translations.

**The construction.**  Write `b = b(a, v)`, `L'_b` for the localized gluing of
`GWMemoir.Neck.Trans257.em257_L` with the cut-off `β'` of `⊕'`, and `L_a` for the localized gluing
of `GWMemoir.Pull257Loc` with the narrow cut-off `χ(x) = β'(2x)`.  Then

  `η = L'_b ξ`,  `w^± = η^± ∘ ψ^±_(a,v)`,  `ζ = L_a(c, w⁺, w⁻)`,

where `ψ^±_(a,v)` are lifts of `φ^±_(a,v)` to the whole cylinder satisfying the hypotheses of
Theorem 5.1 (`pull257_Lifts`).  In the memoir's terms:
* `η⁺` is `⊕'_b(ξ) - c` on `(0, R(b)/2 + 1) × S¹`, so `w⁺` is (M3) before the factor `β_a/γ_a`:
  the multiplication by `β'_b` (A2), localized by Proposition 2.8 of [28], composed with `φ` (A3,
  Theorem 5.1);
* `η⁻(s' , t')` is `⊕'_b(ξ) - c` on `(R(b)/2 - 1, R(b)) × S¹` in the coordinates `(s', t')`, so
  `w⁻` is (M4) before the factor: the cut-off of the `u⁻` term (B1, B2), composed with
  `φ⁻` (B3);
* `L_a` reassembles the two pieces on the `a`-neck (the windows that move with `a`, A4/B4).

Each step is sc-smooth: `(b, ξ) ↦ L'_b ξ` (`em257_isScFam_L`), `(a, v, [u]) ↦ [u ∘ ψ̄^±_(a,v)]`
(`GWMemoir.Comp51.memoir_theorem_5_1`, `GWMemoir.Comp51.pull257_theorem_5_1_neg`) and
`(a, ζ) ↦ L_a ζ` (`pull257_isScFam_L`).  At `a = 0`, `b = 0` and both gluings are the identity, so
`ζ^± = ξ^± ∘ φ^±`.

**The condition on the middle of the neck** (`pull257_Middle`).  The two pieces are glued where
`χ(s - R(a)/2)` is neither `0` nor `1`, that is for `|s - R(a)/2| < 1/2`.  There `w⁺` and `w⁻`
both represent `⊕'_b(ξ) ∘ φ - c` if `φ` maps `s < R(a)/2 + 1/2` into `s < R(b)/2 + 1` and
`s > R(a)/2 - 1/2` into `s > R(b)/2 - 1`: `φ` moves the middle circle of the `a`-neck by less than
`1/2` from the middle circle of the `b`-neck.  For `φ = id + d + r` near `a = 0` this holds when
the translation lengths `Re d⁺` and `-Re d⁻` differ by less than `1` and `r` is small in the middle
of the neck (`R(b) - R(a)` is then close to `Re d⁺ - Re d⁻`); for larger differences of the
translation lengths the memoir's windows would have to be placed differently, which is not done
here.

**The lifts** (`pull257_Lifts`).  The memoir's `φ_(a,v)` is defined on the half-cylinders and
Theorem 5.1 is stated there; the library's spaces on `ℝ^± × S¹` are quotients of spaces on
`ℝ × S¹`, so the maps enter through lifts `ψ^±` on all of `ℝ²` with the hypotheses of Theorem 5.1
(`c51_PosHyp`, `pull257_NegHyp`) that agree with `φ^±` on the parts of the necks that are used:
`0 < s < R(a)/2 + 1` and `-(R(a)/2 + 1) < s' < 0` (all of `ℝ^±` for `a = 0`).  For the normal form
(5.5) these are the maps `id + d^± + r^±` of the memoir, extended past `s = 0`.

## Main results

* `pull257_Lifts`, `pull257_Middle`: the hypotheses (named propositions about the data).
* `pull257_isScSmooth_Zp`, `pull257_isScSmooth_Zm`: the maps `ζ^±` are sc-smooth.
* **`pull257_pullP`, `pull257_pullM`**: they are one-sided pull-backs, so `em257_PullP` and
  `em257_PullM` hold.
* **`memoir_theorem_2_57_of_lifts`**: Theorem 2.57 for every family with such lifts and the
  condition on the middle of the neck.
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
with `φ^±` on the parts of the necks that are used. -/
structure pull257_Lifts (D : tr257_Data W) (Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ) : Prop where
  pos : GWMemoir.Comp51.c51_PosHyp D.dom Ψp
  neg : GWMemoir.Comp51.pull257_NegHyp D.dom Ψm
  eqP : ∀ p ∈ D.dom, ∀ x : ℝ × ℝ, 0 < x.1 → (p.1 = 0 ∨ x.1 < glLength p.1 / 2 + 1) →
    Ψp (p, x) = ((D.Fp p (x.1 + x.2 * Complex.I)).re, (D.Fp p (x.1 + x.2 * Complex.I)).im)
  eqM : ∀ p ∈ D.dom, ∀ x : ℝ × ℝ, x.1 < 0 → (p.1 = 0 ∨ -(glLength p.1 / 2 + 1) < x.1) →
    Ψm (p, x) = ((D.Fm p (x.1 + x.2 * Complex.I)).re, (D.Fm p (x.1 + x.2 * Complex.I)).im)

/-- **The condition on the middle of the neck**: for `a ≠ 0`, `φ_(a,v)` maps `s < R(a)/2 + 1/2`
into `s < R(b)/2 + 1` and `s > R(a)/2 - 1/2` into `s > R(b)/2 - 1`. -/
def pull257_Middle (D : tr257_Data W) : Prop :=
  ∀ p ∈ D.dom, p.1 ≠ 0 → ∀ z ∈ tr257_stripP p.1,
    (z.re < glLength p.1 / 2 + 1 / 2 → (D.Fp p z).re < glLength (D.b p) / 2 + 1) ∧
    (glLength p.1 / 2 - 1 / 2 < z.re → glLength (D.b p) / 2 - 1 < (D.Fp p z).re)

end Hyp

/-! ## 2. The maps -/

section Maps

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ}

local notation "Ep" => scPair δ h0 hmono
local notation "Hp" => scHalfPos δ h0 hmono
local notation "Hn" => scHalfNeg δ h0 hmono
local notation "Q" => (ScBanach.prod (ScBanach.const (ℂ × W)) (scPair δ h0 hmono)) 0

/-- `(a, v, ξ) ↦ (b(a, v), ξ)`. -/
def pull257_bOp (D : tr257_Data W) (q : Q) : ((ScBanach.const ℂ).prod Ep) 0 := (D.b q.1, q.2)

/-- `η = L'_{b(a,v)} ξ`, the localized gluing on the `b`-neck. -/
def pull257_Lb (D : tr257_Data W) (q : Q) : Ep 0 :=
  famMap (em257_L δ h0 hmono hβ') (pull257_bOp δ h0 hmono D q)

/-- `w⁺ = η⁺ ∘ ψ⁺_(a,v)` (Theorem 5.1). -/
def pull257_Wp (hL : pull257_Lifts D Ψp Ψm) (q : Q) : Hp 0 :=
  GWMemoir.Comp51.c51_Φpos 3 δ h0 hmono hL.pos
    (q.1, em257_πp δ h0 hmono 0 (pull257_Lb δ h0 hmono hβ' D q))

/-- `w⁻ = η⁻ ∘ ψ⁻_(a,v)` (Theorem 5.1 on the `-` side). -/
def pull257_Wm (hL : pull257_Lifts D Ψp Ψm) (q : Q) : Hn 0 :=
  GWMemoir.Comp51.pull257_Φneg 3 δ h0 hmono hL.neg
    (q.1, em257_πn δ h0 hmono 0 (pull257_Lb δ h0 hmono hβ' D q))

/-- `(a, v, ξ) ↦ (a, (c, w⁺, w⁻))`. -/
def pull257_Y (hL : pull257_Lifts D Ψp Ψm) (q : Q) : ((ScBanach.const ℂ).prod Ep) 0 :=
  (q.1.1, (q.2.1, pull257_Wp δ h0 hmono hβ' hL q, pull257_Wm δ h0 hmono hβ' hL q))

/-- `ζ = L_a(c, w⁺, w⁻)`, the localized gluing on the `a`-neck with the narrow cut-off. -/
def pull257_La (hL : pull257_Lifts D Ψp Ψm) (q : Q) : Ep 0 :=
  famMap (pull257_L δ h0 hmono (pull257_locG_narrow hβ')) (pull257_Y δ h0 hmono hβ' hL q)

/-- **The `+` pull-back** `ζ⁺`. -/
def pull257_Zp (hL : pull257_Lifts D Ψp Ψm) (q : Q) : Hp 0 :=
  em257_πp δ h0 hmono 0 (pull257_La δ h0 hmono hβ' hL q)

/-- **The `-` pull-back** `ζ⁻`. -/
def pull257_Zm (hL : pull257_Lifts D Ψp Ψm) (q : Q) : Hn 0 :=
  em257_πn δ h0 hmono 0 (pull257_La δ h0 hmono hβ' hL q)

/-! ### Sc-smoothness -/

lemma pull257_isScDomain_dom (D : tr257_Data W) :
    IsScDomain (ScBanach.const (ℂ × W)) D.dom := by
  have := (isScDomain_univ (ScBanach.const (ℂ × W))).inter_isOpen D.isOpen_dom
  rwa [univ_inter] at this

lemma pull257_isScSmooth_bOp (D : tr257_Data W) :
    IsScSmooth (famDom Ep D.dom) (pull257_bOp δ h0 hmono D) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  have : FiniteDimensional ℝ ((ScBanach.const ℂ) 0) := (inferInstance : FiniteDimensional ℝ ℂ)
  have hb : IsScSmooth (E := ScBanach.const (ℂ × W)) (F := ScBanach.const ℂ) D.dom
      (fun p : (ScBanach.const (ℂ × W)) 0 => (D.b p : (ScBanach.const ℂ) 0)) :=
    isScSmooth_of_contDiffOn_const_finiteDim (pull257_isScDomain_dom D) D.b_smooth
  have h1 := IsScSmooth.comp (E := (ScBanach.const (ℂ × W)).prod Ep)
    (F := ScBanach.const (ℂ × W)) (G := ScBanach.const ℂ) (U := famDom Ep D.dom) (V := D.dom)
    (g := fun p : (ScBanach.const (ℂ × W)) 0 => (D.b p : (ScBanach.const ℂ) 0))
    (f := ScBanach.prodFstOp (ScBanach.const (ℂ × W)) Ep 0) hU (pull257_isScDomain_dom D) hb
      ((ScBanach.prodFstOp (ScBanach.const (ℂ × W)) Ep).isScSmooth hU) fun q hq => hq
  exact IsScSmooth.scPair hU h1 ((ScBanach.prodSndOp (ScBanach.const (ℂ × W)) Ep).isScSmooth hU)

lemma pull257_isScSmooth_Lb (D : tr257_Data W) :
    IsScSmooth (famDom Ep D.dom) (pull257_Lb δ h0 hmono hβ' D) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  have hV : IsScDomain ((ScBanach.const ℂ).prod Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2} := by
    rw [← Glue249.famDom_ballπ_pair]
    exact isScDomain_famDom (isOpen_ballπ _)
  have hL : IsScSmooth (E := (ScBanach.const ℂ).prod Ep) (F := Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2}
      (famMap (em257_L δ h0 hmono hβ')) := fun n => by
    rw [← Glue249.famDom_ballπ_pair]
    exact (em257_isScFam_L δ h0 hmono hβ' n).isSck (isOpen_ballπ _)
  exact IsScSmooth.comp hU hV hL (pull257_isScSmooth_bOp δ h0 hmono D) fun q hq => D.b_lt q.1 hq

lemma pull257_isScSmooth_Wp (hL : pull257_Lifts D Ψp Ψm) :
    IsScSmooth (famDom Ep D.dom) (pull257_Wp δ h0 hmono hβ' hL) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  have hU' := isScDomain_famDom (X := Hp) D.isOpen_dom
  have h1 : IsScSmooth (famDom Ep D.dom) (Polyfold.scPair
      (ScBanach.prodFstOp (ScBanach.const (ℂ × W)) Ep 0)
      (em257_πp δ h0 hmono 0 ∘ pull257_Lb δ h0 hmono hβ' D)) :=
    IsScSmooth.scPair hU ((ScBanach.prodFstOp (ScBanach.const (ℂ × W)) Ep).isScSmooth hU)
      (IsScSmooth.comp hU (isScDomain_univ _)
        ((em257_πp δ h0 hmono).isScSmooth (isScDomain_univ _))
        (pull257_isScSmooth_Lb δ h0 hmono hβ' D) fun _ _ => trivial)
  exact IsScSmooth.comp hU hU' (GWMemoir.Comp51.memoir_theorem_5_1 3 δ h0 hmono hL.pos).1 h1
    fun q hq => hq

lemma pull257_isScSmooth_Wm (hL : pull257_Lifts D Ψp Ψm) :
    IsScSmooth (famDom Ep D.dom) (pull257_Wm δ h0 hmono hβ' hL) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  have hU' := isScDomain_famDom (X := Hn) D.isOpen_dom
  have h1 : IsScSmooth (famDom Ep D.dom) (Polyfold.scPair
      (ScBanach.prodFstOp (ScBanach.const (ℂ × W)) Ep 0)
      (em257_πn δ h0 hmono 0 ∘ pull257_Lb δ h0 hmono hβ' D)) :=
    IsScSmooth.scPair hU ((ScBanach.prodFstOp (ScBanach.const (ℂ × W)) Ep).isScSmooth hU)
      (IsScSmooth.comp hU (isScDomain_univ _)
        ((em257_πn δ h0 hmono).isScSmooth (isScDomain_univ _))
        (pull257_isScSmooth_Lb δ h0 hmono hβ' D) fun _ _ => trivial)
  exact IsScSmooth.comp hU hU' (GWMemoir.Comp51.pull257_theorem_5_1_neg 3 δ h0 hmono hL.neg).1 h1
    fun q hq => hq

lemma pull257_isScSmooth_Y (hL : pull257_Lifts D Ψp Ψm) :
    IsScSmooth (famDom Ep D.dom) (pull257_Y δ h0 hmono hβ' hL) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  exact IsScSmooth.scPair hU ((tr257_fstA δ h0 hmono).isScSmooth hU)
    (IsScSmooth.scPair hU ((em257_constOp δ h0 hmono).isScSmooth hU)
      (IsScSmooth.scPair hU (pull257_isScSmooth_Wp δ h0 hmono hβ' hL)
        (pull257_isScSmooth_Wm δ h0 hmono hβ' hL)))

lemma pull257_isScSmooth_La (hL : pull257_Lifts D Ψp Ψm) :
    IsScSmooth (famDom Ep D.dom) (pull257_La δ h0 hmono hβ' hL) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  have hV : IsScDomain ((ScBanach.const ℂ).prod Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2} := by
    rw [← Glue249.famDom_ballπ_pair]
    exact isScDomain_famDom (isOpen_ballπ _)
  exact IsScSmooth.comp hU hV (pull257_isScSmooth_L δ h0 hmono (pull257_locG_narrow hβ'))
    (pull257_isScSmooth_Y δ h0 hmono hβ' hL) fun q hq => tr257_lt_half (D := D) (p := q.1) hq

/-- **`ζ⁺` is sc-smooth** on `(D_ε × V) ⊕ E`. -/
theorem pull257_isScSmooth_Zp (hL : pull257_Lifts D Ψp Ψm) :
    IsScSmooth (famDom Ep D.dom) (pull257_Zp δ h0 hmono hβ' hL) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  exact IsScSmooth.comp hU (isScDomain_univ _)
    ((em257_πp δ h0 hmono).isScSmooth (isScDomain_univ _))
    (pull257_isScSmooth_La δ h0 hmono hβ' hL) (fun _ _ => trivial)

/-- **`ζ⁻` is sc-smooth** on `(D_ε × V) ⊕ E`. -/
theorem pull257_isScSmooth_Zm (hL : pull257_Lifts D Ψp Ψm) :
    IsScSmooth (famDom Ep D.dom) (pull257_Zm δ h0 hmono hβ' hL) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  exact IsScSmooth.comp hU (isScDomain_univ _)
    ((em257_πn δ h0 hmono).isScSmooth (isScDomain_univ _))
    (pull257_isScSmooth_La δ h0 hmono hβ' hL) (fun _ _ => trivial)

end Maps

/-! ## 3. Pointwise identities -/

section Points

lemma pull257_rot_eq {θ t θ' t' : ℝ} (h : ∃ k : ℤ, t - θ = t' - θ' + k) : rot θ t = rot θ' t' := by
  obtain ⟨k, hk⟩ := h
  have hk0 : ((k : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
  have e : (t : UnitAddCircle) - (θ : UnitAddCircle) =
      (t' : UnitAddCircle) - (θ' : UnitAddCircle) := by
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, hk, AddCircle.coe_add, hk0, add_zero]
  simp only [rot, e]

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W}

lemma pull257_Fm_int (p : ℂ × W) (w : ℂ) (k : ℤ) :
    D.Fm p (w + k * Complex.I) = D.Fm p w + k * Complex.I := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := D.Fm_per p (w + n * Complex.I)
    push_cast at ih ⊢
    rw [show w + (n + 1) * Complex.I = w + n * Complex.I + Complex.I by ring, this, ih]; ring
  | pred n ih =>
    have := D.Fm_per p (w + (-(n : ℂ) - 1) * Complex.I)
    push_cast at ih ⊢
    rw [show w + (-(n : ℂ) - 1) * Complex.I + Complex.I = w + -(n : ℂ) * Complex.I by ring, ih]
      at this
    linear_combination -this

/-- **The two ways of reaching the `-` coordinates of `Z'_b`**: for `a ≠ 0` and `z = s + it` in
`Z_a`, `(s', t') ∘ φ⁻ ∘ (s - R(a), t - ϑ(a)) = φ⁺` in the strip coordinates. -/
lemma pull257_compat_cyl {p : ℂ × W} (hp : p ∈ D.dom) (ha : p.1 ≠ 0) {x : ℝ × ℝ}
    (hz : (x.1 + x.2 * Complex.I : ℂ) ∈ tr257_stripP p.1) :
    shT (-glLength (D.b p)) (-glTwist (D.b p))
        (tr257_cylMap (D.Fm p) (shT (glLength p.1) (glTwist p.1) x)) =
      tr257_cylMap (D.Fp p) x := by
  obtain ⟨k₁, hk₁⟩ := rot_int (glTwist p.1) x.2
  obtain ⟨k, hk⟩ := D.compat p hp ha _ hz
  set x' := shT (glLength p.1) (glTwist p.1) x with hx'
  set w := D.Fp p (x.1 + x.2 * Complex.I) with hw
  have e : (x'.1 : ℂ) + (x'.2 : ℂ) * Complex.I =
      (x.1 + x.2 * Complex.I - (glLength p.1 + glTwist p.1 * Complex.I)) + k₁ * Complex.I := by
    rw [hx']
    simp only [shT, hk₁]; push_cast; ring
  have hF : D.Fm p ((x'.1 : ℂ) + (x'.2 : ℂ) * Complex.I) =
      w - (glLength (D.b p) + glTwist (D.b p) * Complex.I) + ((k + k₁ : ℤ) : ℂ) * Complex.I := by
    rw [e, pull257_Fm_int, hk]; push_cast; ring
  have h1 : tr257_cylMap (D.Fm p) x' =
      ((w - (glLength (D.b p) + glTwist (D.b p) * Complex.I) +
          ((k + k₁ : ℤ) : ℂ) * Complex.I).re,
        rot 0 (w - (glLength (D.b p) + glTwist (D.b p) * Complex.I) +
          ((k + k₁ : ℤ) : ℂ) * Complex.I).im) := by
    rw [tr257_cylMap, hF]
  have h2 : tr257_cylMap (D.Fp p) x = (w.re, rot 0 w.im) := rfl
  rw [h1, h2]
  refine Prod.ext ?_ ?_
  · simp only [shT, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im]
    ring
  · simp only [shT, rot_rot, zero_add]
    refine pull257_rot_eq ⟨k + k₁, ?_⟩
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.intCast_re, Complex.intCast_im]
    push_cast
    ring

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- The `+` representative of `L'_b ξ`. -/
def pull257_uη (b : ℂ) (u v : H (3 + 0) (hdm 0)) : H (3 + 0) (hdm 0) :=
  u + (-1 : ℝ) • stK (em257_MP hβ') lA lB (3 + 0) (hdm 0) (cc b) u +
    stK (em257_MP hβ') lA lC (3 + 0) (hdm 0) (cc b) v

/-- The `-` representative of `L'_b ξ`. -/
def pull257_vη (b : ℂ) (u v : H (3 + 0) (hdm 0)) : H (3 + 0) (hdm 0) :=
  v + (-1 : ℝ) • stK (em257_MM hβ') lD lC (3 + 0) (hdm 0) (cc b) v +
    stK (em257_MM hβ') lD lB (3 + 0) (hdm 0) (cc b) u

variable {δ h0 hmono}

/-- **`c + (L'_b ξ)⁺ = ⊕'_b ξ` on `(0, R(b)/2 + 1) × S¹`**, on representatives. -/
lemma pull257_glueP {b : ℂ} (hb0 : b ≠ 0) (hb2 : ‖b‖ < 1 / 2) {ξ : Ep 0} {u v : H (3 + 0) (hdm 0)}
    (hu : qP δ h0 hmono 0 u = ξ.2.1) (hv : qN δ h0 hmono 0 v = ξ.2.2) {U : H (3 + 0) (hdm 0)}
    (hU : qZ δ h0 hmono (R := glLength b) 0 U =
      (Phi δ h0 hmono hβ' (two_le_glLength hb0 hb2) (glTwist b) 0 ξ).1) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength b / 2 + 1) →
      ξ.1 + (vl (pull257_uη δ h0 hmono hβ' b u v)) y = (vl U) y := by
  have hR4 := four_lt_glLength hb0 hb2
  have hrep := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ'
    (two_le_glLength hb0 hb2) (glTwist b) ξ.1 u v
  rw [hu, hv] at hrep
  have eU := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioo 0 (glLength b))
    (hI := measurableSet_Ioo) (m := 0) (hU.trans hrep)
  filter_upwards [eU, tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ' (glLength b)
      (glLength b) (glTwist b) ξ.1 u v, em257_val_wP δ h0 hmono hβ' b u v] with y e1 e2 e3 hy
  rw [e1 ⟨hy.1, by linarith [hy.2]⟩, e2, pull257_uη, e3,
    chiZ_one ⟨hy.1.le, by linarith [hy.2]⟩, em257_Gp_of_le hβ' (by linarith [hy.2])]
  simp only [βa]
  ring

/-- **`c + (L'_b ξ)⁻(s - R, t - ϑ) = ⊕'_b ξ` on `(R(b)/2 - 1, R(b)) × S¹`**, on
representatives. -/
lemma pull257_glueM {b : ℂ} (hb0 : b ≠ 0) (hb2 : ‖b‖ < 1 / 2) {ξ : Ep 0} {u v : H (3 + 0) (hdm 0)}
    (hu : qP δ h0 hmono 0 u = ξ.2.1) (hv : qN δ h0 hmono 0 v = ξ.2.2) {U : H (3 + 0) (hdm 0)}
    (hU : qZ δ h0 hmono (R := glLength b) 0 U =
      (Phi δ h0 hmono hβ' (two_le_glLength hb0 hb2) (glTwist b) 0 ξ).1) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo (glLength b / 2 - 1) (glLength b) →
      ξ.1 + (vl (pull257_vη δ h0 hmono hβ' b u v)) (shT (glLength b) (glTwist b) y) =
        (vl U) y := by
  have hR4 := four_lt_glLength hb0 hb2
  have hrep := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ'
    (two_le_glLength hb0 hb2) (glTwist b) ξ.1 u v
  rw [hu, hv] at hrep
  have eU := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioo 0 (glLength b))
    (hI := measurableSet_Ioo) (m := 0) (hU.trans hrep)
  have hq3 := (measurePreserving_shT (glLength b) (glTwist b)).quasiMeasurePreserving
  filter_upwards [eU, tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ' (glLength b)
      (glLength b) (glTwist b) ξ.1 u v, hq3.ae (em257_val_wM δ h0 hmono hβ' b u v),
      ae_snd_mem] with y e1 e2 e3 e4 hy
  have hy' : (shT (glLength b) (glTwist b) y).1 + glLength b / 2 = y.1 - glLength b / 2 := by
    simp only [shT]; ring
  rw [e1 ⟨by linarith [hy.1], hy.2⟩, e2, pull257_vη, e3, shT_shT e4, hy',
    chiZ_one ⟨by linarith [hy.1], hy.2.le⟩, em257_Gm_of_ge hβ' (by linarith [hy.1])]
  simp only [βa]
  ring

/-- **The `+` piece**: `c + w⁺ = ⊕'_b(ξ) ∘ φ` on `(0, R(a)/2 + 1/2) × S¹`, for `a ≠ 0`. -/
lemma pull257_ptP {Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ} (hL : pull257_Lifts D Ψp Ψm)
    (hMid : pull257_Middle D) {p : ℂ × W} (hp : p ∈ D.dom) (ha : p.1 ≠ 0) {ξ : Ep 0}
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ξ.2.1) (hv : qN δ h0 hmono 0 v = ξ.2.2)
    {U : H (3 + 0) (hdm 0)}
    (hU : qZ δ h0 hmono (R := glLength (D.b p)) 0 U =
      (Phi δ h0 hmono hβ' (two_le_glLength (D.b_ne p hp ha) (D.b_lt p hp)) (glTwist (D.b p)) 0
        ξ).1)
    {w : H (3 + 0) (hdm 0)}
    (hw : (vl w) =ᵐ[cyl] fun x => (vl pull257_uη δ h0 hmono hβ' (D.b p) u v)
      (GWMemoir.Comp51.c51_bar (fun y => Ψp (p, y)) x)) :
    ∀ᵐ x ∂cyl, 0 < x.1 → x.1 < glLength p.1 / 2 + 1 / 2 →
      ξ.1 + (vl w) x = (vl U) (tr257_cylMap (D.Fp p) x) := by
  have hR4 := four_lt_glLength ha (tr257_lt_half hp)
  have hA0 := pull257_glueP hβ' (D.b_ne p hp ha) (D.b_lt p hp) hu hv hU
  obtain ⟨c, M, hψ⟩ := hL.pos.hyp.cond hp
  filter_upwards [hw, (GWMemoir.Comp51.c51_quasi hψ).ae hA0] with x e1 e2 hx1 hx2
  have hz : ((x.1 : ℂ) + x.2 * Complex.I) ∈ tr257_stripP p.1 :=
    ⟨by simpa using hx1, Or.inr (by simp; linarith)⟩
  have hbar : GWMemoir.Comp51.c51_bar (fun y => Ψp (p, y)) x = tr257_cylMap (D.Fp p) x := by
    simp only [GWMemoir.Comp51.c51_bar, GWMemoir.Comp51.c51_w,
      hL.eqP p hp x hx1 (Or.inr (by linarith)), tr257_cylMap]
  rw [e1, ← hbar]
  refine e2 ?_
  rw [hbar]
  exact ⟨(D.Fp_maps p hp _ hz).1, (hMid p hp ha _ hz).1 (by simpa using hx2)⟩

/-- **The `-` piece**: `c + w⁻(s - R(a), t - ϑ(a)) = ⊕'_b(ξ) ∘ φ` on
`(R(a)/2 - 1/2, R(a)) × S¹`, for `a ≠ 0`. -/
lemma pull257_ptM {Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ} (hL : pull257_Lifts D Ψp Ψm)
    (hMid : pull257_Middle D) {p : ℂ × W} (hp : p ∈ D.dom) (ha : p.1 ≠ 0) {ξ : Ep 0}
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ξ.2.1) (hv : qN δ h0 hmono 0 v = ξ.2.2)
    {U : H (3 + 0) (hdm 0)}
    (hU : qZ δ h0 hmono (R := glLength (D.b p)) 0 U =
      (Phi δ h0 hmono hβ' (two_le_glLength (D.b_ne p hp ha) (D.b_lt p hp)) (glTwist (D.b p)) 0
        ξ).1)
    {w : H (3 + 0) (hdm 0)}
    (hw : (vl w) =ᵐ[cyl] fun x => (vl pull257_vη δ h0 hmono hβ' (D.b p) u v)
      (GWMemoir.Comp51.c51_bar (fun y => Ψm (p, y)) x)) :
    ∀ᵐ x ∂cyl, glLength p.1 / 2 - 1 / 2 < x.1 → x.1 < glLength p.1 →
      ξ.1 + (vl w) (shT (glLength p.1) (glTwist p.1) x) = (vl U) (tr257_cylMap (D.Fp p) x) := by
  have hR4 := four_lt_glLength ha (tr257_lt_half hp)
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
  filter_upwards [hq2.ae ((GWMemoir.Comp51.c51_quasi hψ).ae hB2), hq2.ae hw] with x e1 e2 hx1 hx2
  have hz : ((x.1 : ℂ) + x.2 * Complex.I) ∈ tr257_stripP p.1 :=
    ⟨by simp; linarith, Or.inr (by simpa using hx2)⟩
  have hx'1 : (shT (glLength p.1) (glTwist p.1) x).1 = x.1 - glLength p.1 := rfl
  have hbar : GWMemoir.Comp51.c51_bar (fun y => Ψm (p, y)) (shT (glLength p.1) (glTwist p.1) x) =
      tr257_cylMap (D.Fm p) (shT (glLength p.1) (glTwist p.1) x) := by
    simp only [GWMemoir.Comp51.c51_bar, GWMemoir.Comp51.c51_w,
      hL.eqM p hp _ (by rw [hx'1]; linarith) (Or.inr (by rw [hx'1]; linarith)), tr257_cylMap]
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
variable {D : tr257_Data W} {Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ}

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

lemma pull257_b_zero {p : ℂ × W} (hp : p ∈ D.dom) (ha : p.1 = 0) : D.b p = 0 := by
  have := D.b_zero p.2 hp.2
  rwa [show ((0 : ℂ), p.2) = p from Prod.ext ha.symm rfl] at this

/-- At `a = 0`, `L'_0 = id`. -/
lemma pull257_Lb_zero {q : ((ScBanach.const (ℂ × W)).prod Ep) 0} (hp : q.1 ∈ D.dom)
    (ha : q.1.1 = 0) : pull257_Lb δ h0 hmono hβ' D q = q.2 := by
  change em257_L δ h0 hmono hβ' (D.b q.1) 0 q.2 = q.2
  rw [pull257_b_zero hp ha]
  exact em257_L_of_not δ h0 hmono hβ' (fun h => h.1 rfl) 0 q.2

lemma pull257_Lb_fst {q : ((ScBanach.const (ℂ × W)).prod Ep) 0} (hp : q.1 ∈ D.dom)
    (ha : q.1.1 ≠ 0) {u v : H (3 + 0) (hdm 0)} (hu : q.2.2.1 = qP δ h0 hmono 0 u)
    (hv : q.2.2.2 = qN δ h0 hmono 0 v) :
    em257_πp δ h0 hmono 0 (pull257_Lb δ h0 hmono hβ' D q) =
      qP δ h0 hmono 0 (pull257_uη δ h0 hmono hβ' (D.b q.1) u v) := by
  have hξ : q.2 = (q.2.1, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v) := Prod.ext rfl (Prod.ext hu hv)
  change (em257_L δ h0 hmono hβ' (D.b q.1) 0 q.2).2.1 = _
  rw [hξ]
  exact em257_L_fstH δ h0 hmono hβ' ⟨D.b_ne q.1 hp ha, D.b_lt q.1 hp⟩ _ u v

lemma pull257_Lb_snd {q : ((ScBanach.const (ℂ × W)).prod Ep) 0} (hp : q.1 ∈ D.dom)
    (ha : q.1.1 ≠ 0) {u v : H (3 + 0) (hdm 0)} (hu : q.2.2.1 = qP δ h0 hmono 0 u)
    (hv : q.2.2.2 = qN δ h0 hmono 0 v) :
    em257_πn δ h0 hmono 0 (pull257_Lb δ h0 hmono hβ' D q) =
      qN δ h0 hmono 0 (pull257_vη δ h0 hmono hβ' (D.b q.1) u v) := by
  have hξ : q.2 = (q.2.1, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v) := Prod.ext rfl (Prod.ext hu hv)
  change (em257_L δ h0 hmono hβ' (D.b q.1) 0 q.2).2.2 = _
  rw [hξ]
  exact em257_L_sndH δ h0 hmono hβ' ⟨D.b_ne q.1 hp ha, D.b_lt q.1 hp⟩ _ u v

/-- The two pieces `w^±` on representatives. -/
lemma pull257_W_rep (hL : pull257_Lifts D Ψp Ψm) {q : ((ScBanach.const (ℂ × W)).prod Ep) 0}
    (hp : q.1 ∈ D.dom) (ha : q.1.1 ≠ 0) {u v : H (3 + 0) (hdm 0)}
    (hu : q.2.2.1 = qP δ h0 hmono 0 u) (hv : q.2.2.2 = qN δ h0 hmono 0 v) :
    ∃ w w' : H (3 + 0) (hdm 0),
      pull257_Wp δ h0 hmono hβ' hL q = qP δ h0 hmono 0 w ∧
      pull257_Wm δ h0 hmono hβ' hL q = qN δ h0 hmono 0 w' ∧
      ((vl w) =ᵐ[cyl] fun x => (vl (pull257_uη δ h0 hmono hβ' (D.b q.1) u v))
        (GWMemoir.Comp51.c51_bar (fun y => Ψp (q.1, y)) x)) ∧
      ((vl w') =ᵐ[cyl] fun x => (vl (pull257_vη δ h0 hmono hβ' (D.b q.1) u v))
        (GWMemoir.Comp51.c51_bar (fun y => Ψm (q.1, y)) x)) := by
  obtain ⟨w, hw1, hw2⟩ := (GWMemoir.Comp51.memoir_theorem_5_1 3 δ h0 hmono hL.pos).2 q.1 hp
    (pull257_uη δ h0 hmono hβ' (D.b q.1) u v)
  obtain ⟨w', hw1', hw2'⟩ := (GWMemoir.Comp51.pull257_theorem_5_1_neg 3 δ h0 hmono hL.neg).2
    q.1 hp (pull257_vη δ h0 hmono hβ' (D.b q.1) u v)
  refine ⟨w, w', ?_, ?_, hw2, hw2'⟩
  · change GWMemoir.Comp51.c51_Φpos 3 δ h0 hmono hL.pos
      (q.1, em257_πp δ h0 hmono 0 (pull257_Lb δ h0 hmono hβ' D q)) = _
    rw [pull257_Lb_fst δ h0 hmono hβ' hp ha hu hv]
    exact hw1
  · change GWMemoir.Comp51.pull257_Φneg 3 δ h0 hmono hL.neg
      (q.1, em257_πn δ h0 hmono 0 (pull257_Lb δ h0 hmono hβ' D q)) = _
    rw [pull257_Lb_snd δ h0 hmono hβ' hp ha hu hv]
    exact hw1'

lemma pull257_La_eq (hL : pull257_Lifts D Ψp Ψm) (q : ((ScBanach.const (ℂ × W)).prod Ep) 0) :
    pull257_La δ h0 hmono hβ' hL q = pull257_L δ h0 hmono (pull257_locG_narrow hβ') q.1.1 0
      (q.2.1, pull257_Wp δ h0 hmono hβ' hL q, pull257_Wm δ h0 hmono hβ' hL q) := rfl

/-- **`ζ⁺` is a one-sided pull-back**: the hypothesis `em257_PullP` of
`memoir_theorem_2_57_of_pull` holds. -/
theorem pull257_pullP (hL : pull257_Lifts D Ψp Ψm) (hMid : pull257_Middle D) :
    em257_PullP δ h0 hmono hβ' D := by
  refine ⟨pull257_Zp δ h0 hmono hβ' hL, pull257_isScSmooth_Zp δ h0 hmono hβ' hL, fun q hq => ?_⟩
  have hp : q.1 ∈ D.dom := hq
  obtain ⟨u, hu⟩ : ∃ u, qP δ h0 hmono 0 u = q.2.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨v, hv⟩ : ∃ v, qN δ h0 hmono 0 v = q.2.2.2 := Submodule.mkQ_surjective _ _
  unfold em257_PullCondP
  by_cases ha : q.1.1 = 0
  · rw [if_pos ha]
    intro u₀ u' hu₀ hu'
    obtain ⟨w, hw1, hw2⟩ := (GWMemoir.Comp51.memoir_theorem_5_1 3 δ h0 hmono hL.pos).2 q.1 hp u₀
    have hZ : pull257_Zp δ h0 hmono hβ' hL q = qP δ h0 hmono 0 w := by
      have hΩ : q.1.1 ∉ omgA := fun h => h.1 ha
      change em257_πp δ h0 hmono 0 (pull257_La δ h0 hmono hβ' hL q) = _
      rw [pull257_La_eq]
      erw [pull257_L_of_not δ h0 hmono _ hΩ]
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
      pull257_W_rep δ h0 hmono hβ' hL hp ha hu.symm hv.symm
    have hZ : pull257_Zp δ h0 hmono hβ' hL q =
        qP δ h0 hmono 0 (w + (-1 : ℝ) •
          stK (pull257_MP (pull257_locG_narrow hβ')) lA lB (3 + 0) (hdm 0) (cc q.1.1) w +
          stK (pull257_MP (pull257_locG_narrow hβ')) lA lC (3 + 0) (hdm 0) (cc q.1.1) w') := by
      change (pull257_La δ h0 hmono hβ' hL q).2.1 = _
      rw [pull257_La_eq, hWp, hWm]
      exact pull257_L_fstH δ h0 hmono _ hΩ q.2.1 w w'
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioi 0)
      (hI := measurableSet_Ioi) (m := 0) (hu'.trans hZ)
    filter_upwards [e, pull257_val_wP δ h0 hmono (pull257_locG_narrow hβ') q.1.1 w w',
      pull257_ptP hβ' hL hMid hp ha hu hv hU hw2,
      pull257_ptM hβ' hL hMid hp ha hu hv hU hw2'] with x x1 x2 x3 x4 hx
    rw [x1 hx.1, x2, pull257_Gp_of_le hβ' (by linarith [hx.2])]
    by_cases h1 : x.1 < glLength q.1.1 / 2 + 1 / 2
    · by_cases h2 : glLength q.1.1 / 2 - 1 / 2 < x.1
      · have A := x3 hx.1 h1
        have B := x4 h2 (by linarith [hx.2])
        linear_combination pull257_χ β' (x.1 - glLength q.1.1 / 2) * A +
          (1 - pull257_χ β' (x.1 - glLength q.1.1 / 2)) * B
      · rw [pull257_χ_one hβ' (by linarith)]
        linear_combination x3 hx.1 h1
    · rw [pull257_χ_zero hβ' (by linarith)]
      linear_combination x4 (by linarith) (by linarith [hx.2])

/-- **`ζ⁻` is a one-sided pull-back** on the window `(R(a)/2 - 1, R(a))`. -/
theorem pull257_pullM (hL : pull257_Lifts D Ψp Ψm) (hMid : pull257_Middle D) :
    em257_PullM δ h0 hmono hβ' D := by
  refine ⟨pull257_Zm δ h0 hmono hβ' hL, pull257_isScSmooth_Zm δ h0 hmono hβ' hL, fun q hq => ?_⟩
  have hp : q.1 ∈ D.dom := hq
  obtain ⟨u, hu⟩ : ∃ u, qP δ h0 hmono 0 u = q.2.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨v, hv⟩ : ∃ v, qN δ h0 hmono 0 v = q.2.2.2 := Submodule.mkQ_surjective _ _
  unfold em257_PullCondM
  by_cases ha : q.1.1 = 0
  · rw [if_pos ha]
    intro v₀ v' hv₀ hv'
    obtain ⟨w, hw1, hw2⟩ :=
      (GWMemoir.Comp51.pull257_theorem_5_1_neg 3 δ h0 hmono hL.neg).2 q.1 hp v₀
    have hZ : pull257_Zm δ h0 hmono hβ' hL q = qN δ h0 hmono 0 w := by
      have hΩ : q.1.1 ∉ omgA := fun h => h.1 ha
      change em257_πn δ h0 hmono 0 (pull257_La δ h0 hmono hβ' hL q) = _
      rw [pull257_La_eq]
      erw [pull257_L_of_not δ h0 hmono _ hΩ]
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
      pull257_W_rep δ h0 hmono hβ' hL hp ha hu.symm hv.symm
    have hZ : pull257_Zm δ h0 hmono hβ' hL q =
        qN δ h0 hmono 0 (w' + (-1 : ℝ) •
          stK (pull257_MM (pull257_locG_narrow hβ')) lD lC (3 + 0) (hdm 0) (cc q.1.1) w' +
          stK (pull257_MM (pull257_locG_narrow hβ')) lD lB (3 + 0) (hdm 0) (cc q.1.1) w) := by
      change (pull257_La δ h0 hmono hβ' hL q).2.2 = _
      rw [pull257_La_eq, hWp, hWm]
      exact pull257_L_sndH δ h0 hmono _ hΩ q.2.1 w w'
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Iio 0)
      (hI := measurableSet_Iio) (m := 0) (hv'.trans hZ)
    have hq := (measurePreserving_shT (glLength q.1.1) (glTwist q.1.1)).quasiMeasurePreserving
    filter_upwards [hq.ae e,
      hq.ae (pull257_val_wM δ h0 hmono (pull257_locG_narrow hβ') q.1.1 w w'), ae_snd_mem,
      pull257_ptP hβ' hL hMid hp ha hu hv hU hw2,
      pull257_ptM hβ' hL hMid hp ha hu hv hU hw2'] with x x1 x2 x0 x3 x4 hx
    have hy1 : (shT (glLength q.1.1) (glTwist q.1.1) x).1 = x.1 - glLength q.1.1 := rfl
    rw [x1 (by rw [hy1, mem_Iio]; linarith [hx.2]), x2, shT_shT x0, hy1,
      pull257_Gm_of_ge hβ' (by linarith [hx.1])]
    have hs : x.1 - glLength q.1.1 + glLength q.1.1 / 2 = x.1 - glLength q.1.1 / 2 := by ring
    rw [hs]
    by_cases h1 : x.1 < glLength q.1.1 / 2 + 1 / 2
    · by_cases h2 : glLength q.1.1 / 2 - 1 / 2 < x.1
      · have A := x3 (by linarith [hx.1]) h1
        have B := x4 h2 hx.2
        linear_combination pull257_χ β' (x.1 - glLength q.1.1 / 2) * A +
          (1 - pull257_χ β' (x.1 - glLength q.1.1 / 2)) * B
      · rw [pull257_χ_one hβ' (by linarith)]
        linear_combination x3 (by linarith [hx.1]) h1
    · rw [pull257_χ_zero hβ' (by linarith)]
      linear_combination x4 (by linarith) hx.2

/-- **Theorem 2.57 for families whose transition lifts to the half-cylinders**
(HWZ, *Applications of Polyfold Theory I*, Theorem 2.57, for normal-form families with `h = 0`):
for a family `D` with lifts `Ψ^±` of `φ^±` (`pull257_Lifts`) and the middle condition
`pull257_Middle`, the transition map is sc-smooth. -/
theorem memoir_theorem_2_57_of_lifts {β : ℝ → ℝ} (hβ : IsCutoff β) (hδ : 0 < δ 0)
    (hL : pull257_Lifts D Ψp Ψm) (hMid : pull257_Middle D) : MemoirTheorem257 δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_of_pull δ h0 hmono hβ hβ' hδ (pull257_pullP δ h0 hmono hβ' hL hMid)
    (pull257_pullM δ h0 hmono hβ' hL hMid)

end Pull

end Trans257

end GWMemoir.Neck
