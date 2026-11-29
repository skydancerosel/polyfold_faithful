import GWMemoir.CutoffChange257

/-!
# Theorem 2.57: the normal form (5.5) of the embeddings, and compactly supported corrections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
and Appendix 5.1, formulas (5.4)–(5.5) (titled "Proof of Theorem 2.56" in our copy of the text).

**The normal form** (Appendix 5.1, p. 136–137, quoting Theorem 1.46 of [28]).  Given `Δ > 1`,
near `(0, v₀)` there is a family `φ̃_(a,v)` of diffeomorphisms of `ℝ⁺ × S¹` onto their images with

  `φ_(a,v)(s,t) = φ̃_(a,v)(s,t)` on `[0, R(a)/2 + Δ] × S¹`   (5.4)
  `φ̃_(a,v)(s,t) = (s,t) + d(a,v) + r(a,v)(s,t)`             (5.5)

with `d` smooth and `r` smooth into `H^{m,ε}(ℝ⁺ × S¹)` for every `m ≥ 3` and `0 < ε < 2π`; and
the analogous statement on the `-` side in the coordinates `(s', t')`.

**How we read it** (`em257_NormalForm`).  In the cylinder coordinates of `GWMemoir.Neck.Trans257`
a map is a lift `F : ℂ → ℂ`, `z = s + it`.  The normal form is a pair of constants `d^±(a,v) ∈ ℂ`
and corrections `r^±(a,v) : ℂ → ℂ`, `1`-periodic in `t`, with
* `Fp(a,v) z = z + d⁺(a,v) + r⁺(a,v)(z)` on the window `0 < s ≤ R(a)/2 + Δ` (all `s > 0` for
  `a = 0`), and `Fm(a,v) z = z + d⁻(a,v) + r⁻(a,v)(z)` on `-(R(a)/2 + Δ) ≤ s' < 0`;
* `d^±` smooth on `D_ε × V`, `r^±` jointly smooth in `(a, v, z)`;
* the memoir's "`r` smooth into `H^{m,ε}` for all `m` and `0 < ε < 2π`", in pointwise form: every
  derivative of `(a, v, z) ↦ r^±(a,v)(z)` is bounded by `C e^{-ε|s|}` on the half-plane, locally
  uniformly in `(a, v)` (`em257_Decay`).  This is the form in which the proof of Theorem 5.1 uses
  the hypothesis ((5.14) and the bound `|Dr| ≤ c e^{-δ_m s}` on p. 141);
* `φ̃^± = id + d^± + r^±` maps the closed half-plane into itself and is injective on the
  half-cylinder (a diffeomorphism onto its image, as `(s,t) + d` with `d₁ > 0` is not onto).

**Compactly supported corrections collapse.**  The embeddings of Theorem 2.57 are holomorphic.  If
`r⁺(a,v)` vanishes on a nonempty open subset of the window (for instance, if it is carried by
`[0, S] × S¹` with `S < 3`), then `Fp(a,v)` agrees with `z ↦ z + d⁺(a,v)` on an open set, hence
on the whole strip by the identity theorem (`em257_Fp_eq_transl`).  So, within the hypotheses of
the theorem, a compactly supported correction is `r = 0` on the strip: the factorization
"translation-rotation ∘ compactly supported diffeomorphism" with a nontrivial second factor does not
occur for holomorphic embeddings.  (In the memoir the compactly supported modification is applied
to the non-holomorphic `ψ_(a,v)` of p. 135, which agree with `φ_(a,v)` only on `Z_a(-h-h₀-1)`;
with `h = 0`, as here, that step is not needed.)  For such families Theorem 2.57 follows from the
translation-rotation case (`memoir_theorem_2_57_compactCorr`), when the translation lengths on the
two sides agree, `Re d⁻ = -Re d⁺`, as in `tr257_IsTransRot`.

## Main results

* `em257_NormalForm`: the class; `em257_normalForm_of_transRot`: translation-rotation families
  are in it, with `r^± = 0`.
* `em257_solves_congr`, `em257_sol_congr`: the equations of `Φ` only see `φ^±` on the strips.
* `em257_linData`: a family that is a translation on the strips, as data with `F(z) = z + d`
  everywhere; `em257_linData_isTransRot`; `em257_Φ_linData`: it has the same `Φ`.
* `em257_Fp_eq_transl`, `em257_Fm_eq_transl`: the identity theorem for the corrections.
* **`memoir_theorem_2_57_compactCorr`**: Theorem 2.57 for families in normal form whose
  corrections vanish for `|s| ≥ S`, `S < 3`, with `Re d⁻ = -Re d⁺`, and any two cut-offs.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

/-! ## 1. The normal form -/

section Class

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The closed half-plane `s ≥ 0`: the half-cylinder `ℝ⁺ × S¹` in the `+` coordinates. -/
def em257_halfP : Set ℂ := {z | 0 ≤ z.re}

/-- The closed half-plane `s' ≤ 0`: the half-cylinder `ℝ⁻ × S¹` in the `-` coordinates. -/
def em257_halfM : Set ℂ := {z | z.re ≤ 0}

/-- The window `0 < s ≤ R(a)/2 + Δ` of (5.4) inside `Z_a` (all of `D_x` for `a = 0`). -/
def em257_winP (a : ℂ) (Δ : ℝ) : Set ℂ :=
  {z | z ∈ tr257_stripP a ∧ (a = 0 ∨ z.re ≤ glLength a / 2 + Δ)}

/-- The window `-(R(a)/2 + Δ) ≤ s' < 0` in the `-` coordinates. -/
def em257_winM (a : ℂ) (Δ : ℝ) : Set ℂ :=
  {z | z ∈ tr257_stripM a ∧ (a = 0 ∨ -(glLength a / 2 + Δ) ≤ z.re)}

/-- **Exponential decay of all derivatives**, locally uniformly in the parameter: for every
`ε < 2π` and every order `k`, the `k`-th derivative of `(p, z) ↦ r p z` is bounded by
`C e^{-ε σ Re z}` on `S`, for `p` near any point of `B` (`σ = 1` on the `+` side, `σ = -1` on the
`-` side). -/
def em257_Decay (B : Set (ℂ × W)) (S : Set ℂ) (σ : ℝ) (r : ℂ × W → ℂ → ℂ) : Prop :=
  ∀ ε < 2 * Real.pi, ∀ k : ℕ, ∀ p₀ ∈ B, ∃ U ∈ 𝓝 p₀, ∃ C : ℝ, ∀ p ∈ U ∩ B, ∀ z ∈ S,
    ‖iteratedFDeriv ℝ k (fun q : (ℂ × W) × ℂ => r q.1 q.2) (p, z)‖ ≤
      C * Real.exp (-(ε * (σ * z.re)))

/-- **The normal form (5.4)–(5.5)** of the embeddings of Theorem 2.57, with the constants `d^±`,
the corrections `r^±` and `Δ > 1`. -/
structure em257_NormalForm (D : tr257_Data W) (Δ : ℝ) (dp dm : ℂ × W → ℂ)
    (rp rm : ℂ × W → ℂ → ℂ) : Prop where
  one_lt_Δ : 1 < Δ
  dp_smooth : ContDiffOn ℝ ∞ dp D.dom
  dm_smooth : ContDiffOn ℝ ∞ dm D.dom
  rp_smooth : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => rp q.1 q.2
  rm_smooth : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => rm q.1 q.2
  rp_per : ∀ p z, rp p (z + Complex.I) = rp p z
  rm_per : ∀ p z, rm p (z + Complex.I) = rm p z
  rp_decay : em257_Decay D.dom em257_halfP 1 rp
  rm_decay : em257_Decay D.dom em257_halfM (-1) rm
  extP_maps : ∀ p ∈ D.dom, ∀ z ∈ em257_halfP, z + dp p + rp p z ∈ em257_halfP
  extM_maps : ∀ p ∈ D.dom, ∀ z ∈ em257_halfM, z + dm p + rm p z ∈ em257_halfM
  extP_inj : ∀ p ∈ D.dom, ∀ z ∈ em257_halfP, ∀ w ∈ em257_halfP,
    (∃ k : ℤ, z + dp p + rp p z = w + dp p + rp p w + k * Complex.I) →
      ∃ k : ℤ, z = w + k * Complex.I
  extM_inj : ∀ p ∈ D.dom, ∀ z ∈ em257_halfM, ∀ w ∈ em257_halfM,
    (∃ k : ℤ, z + dm p + rm p z = w + dm p + rm p w + k * Complex.I) →
      ∃ k : ℤ, z = w + k * Complex.I
  /-- (5.4) on the `+` side. -/
  Fp_eq : ∀ p ∈ D.dom, ∀ z ∈ em257_winP p.1 Δ, D.Fp p z = z + dp p + rp p z
  /-- (5.4) on the `-` side. -/
  Fm_eq : ∀ p ∈ D.dom, ∀ z ∈ em257_winM p.1 Δ, D.Fm p z = z + dm p + rm p z

variable {D : tr257_Data W} {c θp θm : ℂ × W → ℝ}

lemma em257_decay_zero (B : Set (ℂ × W)) (S : Set ℂ) (σ : ℝ) :
    em257_Decay B S σ (fun _ _ => 0) := by
  intro ε _ k p₀ _
  refine ⟨univ, univ_mem, 0, fun p _ z _ => ?_⟩
  rw [zero_mul]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  · rw [iteratedFDeriv_const_of_ne hk.ne']; simp

/-- **Translation-rotation families are in normal form**, with `r^± = 0`. -/
theorem em257_normalForm_of_transRot (hT : tr257_IsTransRot D c θp θm) :
    em257_NormalForm D 2 (fun p => c p + θp p * Complex.I) (fun p => -c p + θm p * Complex.I)
      (fun _ _ => 0) (fun _ _ => 0) where
  one_lt_Δ := by norm_num
  dp_smooth := (Complex.ofRealCLM.contDiff.comp_contDiffOn hT.c_smooth).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hT.θp_smooth).mul contDiffOn_const)
  dm_smooth := (Complex.ofRealCLM.contDiff.comp_contDiffOn hT.c_smooth).neg.add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hT.θm_smooth).mul contDiffOn_const)
  rp_smooth := contDiff_const
  rm_smooth := contDiff_const
  rp_per _ _ := rfl
  rm_per _ _ := rfl
  rp_decay := em257_decay_zero _ _ _
  rm_decay := em257_decay_zero _ _ _
  extP_maps p hp z hz := by
    simp only [em257_halfP, mem_ofPred_eq] at hz ⊢
    simp; linarith [hT.c_nonneg p hp]
  extM_maps p hp z hz := by
    simp only [em257_halfM, mem_ofPred_eq] at hz ⊢
    simp; linarith [hT.c_nonneg p hp]
  extP_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  extM_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  Fp_eq p hp z _ := by rw [hT.Fp_eq p hp z, add_zero]
  Fm_eq p hp z _ := by rw [hT.Fm_eq p hp z, add_zero]

end Class

/-! ## 2. The equations only see the maps on the strips -/

section Congr

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'}

local notation "Ep" => scPair δ h0 hmono

lemma em257_solves_of_congr {a b : ℂ} {fp fp' fm fm' : ℝ × ℝ → ℝ × ℝ}
    (hp : ∀ x : ℝ × ℝ, 0 < x.1 → (a = 0 ∨ x.1 < glLength a) → fp x = fp' x)
    (hm : a = 0 → ∀ x : ℝ × ℝ, x.1 < 0 → fm x = fm' x) {ξ η : Ep 0}
    (h : tr257_Solves δ h0 hmono hβ hβ' a b fp fm ξ η) :
    tr257_Solves δ h0 hmono hβ hβ' a b fp' fm' ξ η := by
  unfold tr257_Solves at h ⊢
  by_cases ha : a = 0
  · rw [dif_pos ha] at h ⊢
    intro u u' v v' hu hu' hv hv'
    obtain ⟨h1, h2⟩ := h u u' v v' hu hu' hv hv'
    refine ⟨?_, ?_⟩
    · filter_upwards [h1] with x hx hx0
      rw [← hp x hx0 (Or.inl ha)]; exact hx hx0
    · filter_upwards [h2] with x hx hx0
      rw [← hm ha x hx0]; exact hx hx0
  · rw [dif_neg ha] at h ⊢
    by_cases hc : ‖a‖ < 1 / 2 ∧ b ≠ 0 ∧ ‖b‖ < 1 / 2
    · rw [dif_pos hc] at h ⊢
      refine ⟨fun U V hU hV => ?_, h.2⟩
      filter_upwards [h.1 U V hU hV] with x hx hxI
      rw [← hp x hxI.1 (Or.inr hxI.2)]; exact hx hxI
    · rw [dif_neg hc] at h; exact h.elim

lemma em257_solves_congr {a b : ℂ} {fp fp' fm fm' : ℝ × ℝ → ℝ × ℝ}
    (hp : ∀ x : ℝ × ℝ, 0 < x.1 → (a = 0 ∨ x.1 < glLength a) → fp x = fp' x)
    (hm : a = 0 → ∀ x : ℝ × ℝ, x.1 < 0 → fm x = fm' x) (ξ : Ep 0) :
    tr257_Solves δ h0 hmono hβ hβ' a b fp fm ξ = tr257_Solves δ h0 hmono hβ hβ' a b fp' fm' ξ :=
  funext fun _ => propext ⟨em257_solves_of_congr hp hm,
    em257_solves_of_congr (fun x h1 h2 => (hp x h1 h2).symm) (fun ha x h => (hm ha x h).symm)⟩

lemma em257_sol_congr {a b : ℂ} {fp fp' fm fm' : ℝ × ℝ → ℝ × ℝ}
    (hp : ∀ x : ℝ × ℝ, 0 < x.1 → (a = 0 ∨ x.1 < glLength a) → fp x = fp' x)
    (hm : a = 0 → ∀ x : ℝ × ℝ, x.1 < 0 → fm x = fm' x) (ξ : Ep 0) :
    tr257_sol δ h0 hmono hβ hβ' a b fp fm ξ = tr257_sol δ h0 hmono hβ hβ' a b fp' fm' ξ := by
  unfold tr257_sol
  rw [em257_solves_congr hp hm ξ]

/-- Two lifts that agree on the strip `0 < s < R(a)` give the same map there. -/
lemma em257_cylMap_congrP {a : ℂ} {F F' : ℂ → ℂ} (h : ∀ z ∈ tr257_stripP a, F z = F' z)
    (x : ℝ × ℝ) (hx : 0 < x.1) (hx' : a = 0 ∨ x.1 < glLength a) :
    tr257_cylMap F x = tr257_cylMap F' x := by
  have hz : (x.1 + x.2 * Complex.I : ℂ) ∈ tr257_stripP a := by
    refine ⟨by simpa using hx, ?_⟩
    rcases hx' with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
  simp only [tr257_cylMap, h _ hz]

lemma em257_cylMap_congrM {F F' : ℂ → ℂ} (h : ∀ z ∈ tr257_stripM 0, F z = F' z)
    (x : ℝ × ℝ) (hx : x.1 < 0) : tr257_cylMap F x = tr257_cylMap F' x := by
  have hz : (x.1 + x.2 * Complex.I : ℂ) ∈ tr257_stripM 0 := ⟨by simpa using hx, Or.inl rfl⟩
  simp only [tr257_cylMap, h _ hz]

end Congr

/-! ## 3. Families that are translations on the strips -/

section Lin

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma em257_sub_mem_stripM {a : ℂ} (ha : a ≠ 0) {z : ℂ} (hz : z ∈ tr257_stripP a) :
    z - (glLength a + glTwist a * Complex.I) ∈ tr257_stripM a := by
  have h2 : z.re < glLength a := by
    rcases hz.2 with h | h
    · exact absurd h ha
    · exact h
  refine ⟨by simp; linarith, Or.inr (by simp; linarith [hz.1])⟩

/-- **A family that is a translation on the strips**, written as data with `F(z) = z + d`
everywhere (same `ε`, `V`, `b`, `H`). -/
def em257_linData (D : tr257_Data W) (dp dm : ℂ × W → ℂ) (hdp : ContDiffOn ℝ ∞ dp D.dom)
    (hdm : ContDiffOn ℝ ∞ dm D.dom)
    (hFp : ∀ p ∈ D.dom, ∀ z ∈ tr257_stripP p.1, D.Fp p z = z + dp p)
    (hFm : ∀ p ∈ D.dom, ∀ z ∈ tr257_stripM p.1, D.Fm p z = z + dm p) : tr257_Data W where
  ε := D.ε
  ε_pos := D.ε_pos
  ε_le := D.ε_le
  V := D.V
  isOpen_V := D.isOpen_V
  b := D.b
  b_smooth := D.b_smooth
  b_zero := D.b_zero
  b_lt := D.b_lt
  b_ne := D.b_ne
  Fp p z := z + dp p
  Fm p z := z + dm p
  Fp_smooth := contDiffOn_snd.add (hdp.comp contDiffOn_fst fun q hq => hq.1)
  Fm_smooth := contDiffOn_snd.add (hdm.comp contDiffOn_fst fun q hq => hq.1)
  Fp_holo _ _ := (differentiable_id.add_const _).differentiableOn
  Fm_holo _ _ := (differentiable_id.add_const _).differentiableOn
  Fp_per _ _ := by ring
  Fm_per _ _ := by ring
  Fp_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  Fm_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  Fp_maps p hp z hz := by
    have := D.Fp_maps p hp z hz
    rwa [hFp p hp z hz] at this
  Fm_maps p hp z hz := by
    have := D.Fm_maps p hp z hz
    rwa [hFm p hp z hz] at this
  compat p hp ha z hz := by
    obtain ⟨k, hk⟩ := D.compat p hp ha z hz
    rw [hFm p hp _ (em257_sub_mem_stripM ha hz), hFp p hp z hz] at hk
    exact ⟨k, hk⟩
  H := D.H
  H_pos := D.H_pos
  covP p hp w hw1 hw2 := by
    obtain ⟨z, hz, k, hk⟩ := D.covP p hp w hw1 hw2
    exact ⟨z, hz, k, by rw [← hFp p hp z hz]; exact hk⟩
  covM p hp ha w hw := by
    obtain ⟨z, hz, k, hk⟩ := D.covM p hp ha w hw
    exact ⟨z, hz, k, by rw [← hFm p hp z hz]; exact hk⟩

variable {D : tr257_Data W} {dp dm : ℂ × W → ℂ} {hdp : ContDiffOn ℝ ∞ dp D.dom}
  {hdm : ContDiffOn ℝ ∞ dm D.dom}
  {hFp : ∀ p ∈ D.dom, ∀ z ∈ tr257_stripP p.1, D.Fp p z = z + dp p}
  {hFm : ∀ p ∈ D.dom, ∀ z ∈ tr257_stripM p.1, D.Fm p z = z + dm p}

/-- The translation length is nonnegative: `φ⁺` maps `s > 0` into `s > 0`. -/
lemma em257_re_dp_nonneg (hFp : ∀ p ∈ D.dom, ∀ z ∈ tr257_stripP p.1, D.Fp p z = z + dp p)
    {p : ℂ × W} (hp : p ∈ D.dom) : 0 ≤ (dp p).re := by
  by_contra hneg
  push Not at hneg
  set t : ℝ := min (-(dp p).re) 1 / 2
  have ht0 : 0 < t := by simp only [t]; exact half_pos (lt_min (by linarith) one_pos)
  have ht1 : t < -(dp p).re := by
    simp only [t]
    linarith [min_le_left (-(dp p).re) 1, lt_min (by linarith : 0 < -(dp p).re) one_pos]
  have ht2 : t ≤ 1 / 2 := by simp only [t]; linarith [min_le_right (-(dp p).re) 1]
  have hz : (t : ℂ) ∈ tr257_stripP p.1 := by
    refine ⟨by simpa using ht0, ?_⟩
    by_cases ha : p.1 = 0
    · exact Or.inl ha
    · right
      have := four_lt_glLength ha (tr257_lt_half hp)
      simp; linarith
  have := (D.Fp_maps p hp _ hz).1
  rw [hFp p hp _ hz] at this
  simp at this
  linarith

/-- **The translation family is translation-rotation**, when `Re d⁻ = -Re d⁺`. -/
theorem em257_linData_isTransRot (hsym : ∀ p ∈ D.dom, (dm p).re = -(dp p).re) :
    tr257_IsTransRot (em257_linData D dp dm hdp hdm hFp hFm) (fun p => (dp p).re)
      (fun p => (dp p).im) (fun p => (dm p).im) where
  c_smooth := Complex.reCLM.contDiff.comp_contDiffOn hdp
  θp_smooth := Complex.imCLM.contDiff.comp_contDiffOn hdp
  θm_smooth := Complex.imCLM.contDiff.comp_contDiffOn hdm
  c_nonneg p hp := em257_re_dp_nonneg hFp hp
  Fp_eq p _ z := by
    change z + dp p = _
    rw [Complex.re_add_im]
  Fm_eq p hp z := by
    change z + dm p = _
    conv_lhs => rw [← Complex.re_add_im (dm p)]
    rw [hsym p hp]
    push_cast; ring

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'}

/-- **The same map `Φ`.** -/
theorem em257_Φ_linData {q : ((ScBanach.const (ℂ × W)).prod (scPair δ h0 hmono)) 0}
    (hq : q.1 ∈ D.dom) :
    tr257_Φ δ h0 hmono hβ hβ' D q =
      tr257_Φ δ h0 hmono hβ hβ' (em257_linData D dp dm hdp hdm hFp hFm) q := by
  unfold tr257_Φ
  refine em257_sol_congr (fun x hx hx' => ?_) (fun ha x hx => ?_) q.2
  · refine em257_cylMap_congrP (a := q.1.1) (fun z hz => ?_) x hx hx'
    exact hFp q.1 hq z hz
  · refine em257_cylMap_congrM (fun z hz => ?_) x hx
    rw [← ha] at hz
    exact hFm q.1 hq z hz

/-- **Theorem 2.57 for families that are translations on the strips**, with the same translation
length on both sides, for any two cut-offs and `0 < δ₀`. -/
theorem memoir_theorem_2_57_of_transl (hdp : ContDiffOn ℝ ∞ dp D.dom)
    (hdm : ContDiffOn ℝ ∞ dm D.dom)
    (hFp : ∀ p ∈ D.dom, ∀ z ∈ tr257_stripP p.1, D.Fp p z = z + dp p)
    (hFm : ∀ p ∈ D.dom, ∀ z ∈ tr257_stripM p.1, D.Fm p z = z + dm p) (hδ : 0 < δ 0)
    (hsym : ∀ p ∈ D.dom, (dm p).re = -(dp p).re) :
    MemoirTheorem257 δ h0 hmono hβ hβ' D := by
  have h := memoir_theorem_2_57_transRot_two_cutoffs δ h0 hmono hβ hβ' hδ
    (em257_linData_isTransRot (hdp := hdp) (hdm := hdm) (hFp := hFp) (hFm := hFm) hsym)
  exact h.congr (isScDomain_famDom D.isOpen_dom) fun q hq => (em257_Φ_linData hq).symm

end Lin

/-! ## 4. Compactly supported corrections: the identity theorem -/

section Identity

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma em257_stripP_open_convex (a : ℂ) :
    IsOpen (tr257_stripP a) ∧ Convex ℝ (tr257_stripP a) := by
  by_cases ha : a = 0
  · have e : tr257_stripP a = {z : ℂ | 0 < z.re} := by
      ext z; simp [tr257_stripP, ha]
    rw [e]
    exact ⟨isOpen_lt continuous_const Complex.continuous_re, convex_halfSpace_re_gt 0⟩
  · have e : tr257_stripP a = {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < glLength a} := by
      ext z; simp [tr257_stripP, ha]
    rw [e]
    exact ⟨(isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const),
      (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)⟩

lemma em257_stripM_open_convex (a : ℂ) :
    IsOpen (tr257_stripM a) ∧ Convex ℝ (tr257_stripM a) := by
  by_cases ha : a = 0
  · have e : tr257_stripM a = {z : ℂ | z.re < 0} := by
      ext z; simp [tr257_stripM, ha]
    rw [e]
    exact ⟨isOpen_lt Complex.continuous_re continuous_const, convex_halfSpace_re_lt 0⟩
  · have e : tr257_stripM a = {z : ℂ | z.re < 0} ∩ {z : ℂ | -glLength a < z.re} := by
      ext z; simp [tr257_stripM, ha]
    rw [e]
    exact ⟨(isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_re),
      (convex_halfSpace_re_lt 0).inter (convex_halfSpace_re_gt _)⟩

/-- **The identity theorem on a strip**: a holomorphic map of the strip that agrees with a
translation near one point is that translation. -/
lemma em257_eqOn_of_eventuallyEq {U : Set ℂ} (hU : IsOpen U ∧ Convex ℝ U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (d : ℂ) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (h : F =ᶠ[𝓝 z₀] fun z => z + d) : ∀ z ∈ U, F z = z + d := fun _ hz =>
  (hF.analyticOnNhd hU.1).eqOn_of_preconnected_of_eventuallyEq
    ((differentiable_id.add_const d).differentiableOn.analyticOnNhd hU.1)
    hU.2.isPreconnected hz₀ h hz

variable {D : tr257_Data W} {Δ : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- The open set `max S 0 < s < 3` lies in the `+` window, and `-3 < s' < -max S 0` in the `-`
window. -/
lemma em257_band_sub_winP (hN : em257_NormalForm D Δ dp dm rp rm) {p : ℂ × W} (hp : p ∈ D.dom)
    (S : ℝ) {z : ℂ} (hz : max S 0 < z.re ∧ z.re < 3) : z ∈ em257_winP p.1 Δ := by
  have h0 : 0 < z.re := lt_of_le_of_lt (le_max_right S 0) hz.1
  by_cases ha : p.1 = 0
  · exact ⟨⟨h0, Or.inl ha⟩, Or.inl ha⟩
  · have hR := four_lt_glLength ha (tr257_lt_half hp)
    have hΔ := hN.one_lt_Δ
    exact ⟨⟨h0, Or.inr (by linarith)⟩, Or.inr (by linarith)⟩

lemma em257_band_sub_winM (hN : em257_NormalForm D Δ dp dm rp rm) {p : ℂ × W} (hp : p ∈ D.dom)
    (S : ℝ) {z : ℂ} (hz : -3 < z.re ∧ z.re < -max S 0) : z ∈ em257_winM p.1 Δ := by
  have h0 : z.re < 0 := lt_of_lt_of_le hz.2 (neg_nonpos.2 (le_max_right S 0))
  by_cases ha : p.1 = 0
  · exact ⟨⟨h0, Or.inl ha⟩, Or.inl ha⟩
  · have hR := four_lt_glLength ha (tr257_lt_half hp)
    have hΔ := hN.one_lt_Δ
    exact ⟨⟨h0, Or.inr (by linarith)⟩, Or.inr (by linarith)⟩

/-- **Compactly supported corrections vanish on the strip (`+` side).**  If `r⁺(a,v)` vanishes
for `s ≥ S`, `S < 3`, then `φ⁺_(a,v)(z) = z + d⁺(a,v)` on the whole strip `Z_a`. -/
theorem em257_Fp_eq_transl (hN : em257_NormalForm D Δ dp dm rp rm) {S : ℝ} (hS : S < 3)
    (hsupp : ∀ p ∈ D.dom, ∀ z : ℂ, S ≤ z.re → rp p z = 0) :
    ∀ p ∈ D.dom, ∀ z ∈ tr257_stripP p.1, D.Fp p z = z + dp p := by
  intro p hp
  set t : ℝ := (max S 0 + 3) / 2
  have ht : max S 0 < t ∧ t < 3 := by
    simp only [t]; constructor <;> linarith [max_lt hS (by norm_num : (0 : ℝ) < 3)]
  have hO : IsOpen {z : ℂ | max S 0 < z.re ∧ z.re < 3} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hz₀ : ((t : ℝ) : ℂ) ∈ {z : ℂ | max S 0 < z.re ∧ z.re < 3} := by simpa using ht
  refine em257_eqOn_of_eventuallyEq (em257_stripP_open_convex p.1) (D.Fp_holo p hp) (dp p)
    (em257_band_sub_winP hN hp S hz₀).1 ?_
  filter_upwards [hO.mem_nhds hz₀] with z hz
  rw [hN.Fp_eq p hp z (em257_band_sub_winP hN hp S hz),
    hsupp p hp z (le_trans (le_max_left S 0) hz.1.le), add_zero]

/-- **Compactly supported corrections vanish on the strip (`-` side).** -/
theorem em257_Fm_eq_transl (hN : em257_NormalForm D Δ dp dm rp rm) {S : ℝ} (hS : S < 3)
    (hsupp : ∀ p ∈ D.dom, ∀ z : ℂ, z.re ≤ -S → rm p z = 0) :
    ∀ p ∈ D.dom, ∀ z ∈ tr257_stripM p.1, D.Fm p z = z + dm p := by
  intro p hp
  set t : ℝ := -((max S 0 + 3) / 2)
  have ht : -3 < t ∧ t < -max S 0 := by
    simp only [t]; constructor <;> linarith [max_lt hS (by norm_num : (0 : ℝ) < 3)]
  have hO : IsOpen {z : ℂ | -3 < z.re ∧ z.re < -max S 0} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hz₀ : ((t : ℝ) : ℂ) ∈ {z : ℂ | -3 < z.re ∧ z.re < -max S 0} := by simpa using ht
  refine em257_eqOn_of_eventuallyEq (em257_stripM_open_convex p.1) (D.Fm_holo p hp) (dm p)
    (em257_band_sub_winM hN hp S hz₀).1 ?_
  filter_upwards [hO.mem_nhds hz₀] with z hz
  rw [hN.Fm_eq p hp z (em257_band_sub_winM hN hp S hz),
    hsupp p hp z (by linarith [le_max_left S 0, hz.2]), add_zero]

/-- **Families in normal form with compactly supported corrections**: `r^±` vanish for
`|s| ≥ S`, `S < 3`, and the translation lengths agree, `Re d⁻ = -Re d⁺`. -/
structure em257_CompactCorr (D : tr257_Data W) (Δ : ℝ) (dp dm : ℂ × W → ℂ)
    (rp rm : ℂ × W → ℂ → ℂ) : Prop extends em257_NormalForm D Δ dp dm rp rm where
  supp : ∃ S < 3, (∀ p ∈ D.dom, ∀ z : ℂ, S ≤ z.re → rp p z = 0) ∧
    (∀ p ∈ D.dom, ∀ z : ℂ, z.re ≤ -S → rm p z = 0)
  sym : ∀ p ∈ D.dom, (dm p).re = -(dp p).re

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

/-- **Theorem 2.57 for families in normal form with compactly supported corrections**, any two
cut-offs, `0 < δ₀`.  (By `em257_Fp_eq_transl`, such a family is a translation on the strips.) -/
theorem memoir_theorem_2_57_compactCorr (hδ : 0 < δ 0)
    (hC : em257_CompactCorr D Δ dp dm rp rm) : MemoirTheorem257 δ h0 hmono hβ hβ' D := by
  obtain ⟨S, hS, hsp, hsm⟩ := hC.supp
  exact memoir_theorem_2_57_of_transl hC.dp_smooth hC.dm_smooth
    (em257_Fp_eq_transl hC.toem257_NormalForm hS hsp)
    (em257_Fm_eq_transl hC.toem257_NormalForm hS hsm) hδ hC.sym

end Identity

/-! ## 5. The class is not empty -/

/-- Translation-rotation families satisfy `em257_CompactCorr` (with `r^± = 0`, `S = 0`). -/
theorem em257_compactCorr_of_transRot {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {D : tr257_Data W} {c θp θm : ℂ × W → ℝ}
    (hT : tr257_IsTransRot D c θp θm) :
    em257_CompactCorr D 2 (fun p => c p + θp p * Complex.I) (fun p => -c p + θm p * Complex.I)
      (fun _ _ => 0) (fun _ _ => 0) where
  toem257_NormalForm := em257_normalForm_of_transRot hT
  supp := ⟨0, by norm_num, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  sym p _ := by simp

/-- The rotation family `tr257_rotData` is in the class. -/
theorem em257_rotData_compactCorr :
    em257_CompactCorr tr257_rotData 2 (fun p => (0 : ℝ) + p.2 * Complex.I)
      (fun p => -(0 : ℝ) + p.2 * Complex.I) (fun _ _ => 0) (fun _ _ => 0) :=
  em257_compactCorr_of_transRot tr257_rotData_isTransRot

end Trans257

end GWMemoir.Neck
