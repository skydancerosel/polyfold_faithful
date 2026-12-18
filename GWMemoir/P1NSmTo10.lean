import GWMemoir.P1NSmTo9

/-!
# The ghost-bubble chart and the smooth chart: the coefficients of the section part

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12 and
Theorem 5.7 (the composition with smooth functions, pp. 107, 164–169) and Lemma 3.17 (p. 72),
for the chart map `N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

The composition operator `p1nsF g` of `GWMemoir.P1NSmTo5` evaluates coefficient functions
`g_{i,k}` at the point `(χ p, χ λ, rec v₁, rec v₂, rec v₃)` of the disc `i`.  Here the
coefficients are the pointwise reading `p1nsXiF` of the section part of the chart map
(`GWMemoir.P1NSmTo8`), multiplied by cut-offs which make them smooth on all of the space of
points and vanish at `0`:

  `g_{i,k}(P) = χ(p) · ρ(λ) · ρ_K(|K|²) · σ_m(⟪ι y, Y⟫) · e_k*(p1nsXiF(a, p(λ), x, A, Z))`,

with `x = place_i(p)` the point of the chart at the centre `zᵢ`, `(a, w) = λ` read in
`ℂ × (ℝ²)³` (`p1nsEnc`), `p(λ)` the triple of values `p1nstEvG s c w` as a point of `Conf₃`
(`p1nsConf`), `A`, `Z` the coordinates of the first two sections, `K = p1nsKE …` and `Y` the
normalized point (`p1nsYf`).

* `p1nsPtOf`, `p1nsLamOf`, `p1nsAOf`, `p1nsZOf`: the readings, continuous linear maps;
* `p1nsConf`, `contMDiffAt_p1nsConf`, `p1nsConf_eq`: the triple of values as a point of `Conf₃`;
* `p1nsData i`: the point `(a, p, x, A, Z)` of `ℂ × Conf₃ × ℝ² × ℝ³ × ℝ²`, `C^∞` where the
  triple is in `Conf₃` (`contMDiffAt_p1nsData`);
* `p1nsKEd`, `p1nsInd`: `K` and `⟪ι y, Y⟫` at a point of that space, `C^∞` where they are
  needed (`contMDiffAt_p1nsKEd`, `contMDiffAt_p1nsInd`);
* `p1nsRK`, `p1nsSig m`: the cut-offs of `|K|²` and of `⟪ι y, Y⟫`;
* **`contDiff_p1nsG`**: the coefficient is `C^∞` for every smooth `ρ` supported where
  `0 < |a| < 1/2` and the triple is in `Conf₃`; **`p1nsCoefG`**: the coefficients as a
  `P1nsCoef` (they vanish at `0`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The point space of the coefficients with `d = 8`. -/
abbrev P1nsPS := Fin 2 ⊕ P1nsIx 8 → ℝ

lemma p1ns_finrank_le : Module.finrank ℝ E2 ≤ Module.finrank ℝ E3 := by
  simp [finrank_euclideanSpace]

/-! ## 1. Readings -/

section Read

/-- The strip point `p` of a point of the coefficients. -/
def p1nsPtOf : P1nsPS →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj (Sum.inl 0)).prod (ContinuousLinearMap.proj (Sum.inl 1))

/-- The parameters `λ ∈ ℝ⁸`. -/
def p1nsLamOf : P1nsPS →L[ℝ] (Fin 8 → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inr (Sum.inl j))

/-- The first section, read in `ℝ³`. -/
def p1nsAOf : P1nsPS →L[ℝ] E3 :=
  ∑ l : Fin (Module.finrank ℝ E3),
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ P1nsIx 8 => ℝ)
      (Sum.inr (Sum.inr (0, l)))).smulRight (Module.finBasis ℝ E3 l)

/-- The second section, read in `ℝ²` through the first two coordinates of `ℝ³`. -/
def p1nsZOf : P1nsPS →L[ℝ] E2 :=
  ∑ l : Fin (Module.finrank ℝ E2),
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ P1nsIx 8 => ℝ)
      (Sum.inr (Sum.inr (1, Fin.castLE p1ns_finrank_le l)))).smulRight (Module.finBasis ℝ E2 l)

lemma p1nsAOf_eq (P : P1nsPS) {A : E3}
    (h : ∀ l, P (Sum.inr (Sum.inr (0, l))) = crd l A) : p1nsAOf P = A := by
  simp only [p1nsAOf, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, h]
  exact (Module.finBasis ℝ E3).sum_repr A

lemma p1nsZOf_eq (P : P1nsPS) {Z : E2}
    (h : ∀ l, P (Sum.inr (Sum.inr (1, l))) = crd l (p1nsI23 Z)) : p1nsZOf P = Z := by
  simp only [p1nsZOf, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, h]
  have e : ∀ l : Fin (Module.finrank ℝ E2),
      crd (Fin.castLE p1ns_finrank_le l : Fin (Module.finrank ℝ E3)) (p1nsI23 Z) = crd l Z :=
    fun l => crd_p1nsI23_castLE l Z
  simp only [e]
  exact (Module.finBasis ℝ E2).sum_repr Z

end Read

/-! ## 2. The triple of values as a point of `Conf₃` -/

section Conf

/-- The triple `p1nstEvG s c w` in `(S²)³`. -/
def p1nsTri (s : Fin 3) (c : p1Conf3) (w : Fin 3 → E2) : S2 × S2 × S2 :=
  (p1nstEvG s c w 0, p1nstEvG s c w 1, p1nstEvG s c w 2)

open Classical in
/-- **The triple of values as a point of `Conf₃`** (the standard triple where two coincide). -/
def p1nsConf (s : Fin 3) (c : p1Conf3) (w : Fin 3 → E2) : p1Conf3 :=
  if h : p1nsTri s c w ∈ p1Conf3 then ⟨_, h⟩ else p1Std

lemma p1nsConf_val (s : Fin 3) (c : p1Conf3) {w : Fin 3 → E2} (h : p1nsTri s c w ∈ p1Conf3) :
    ((p1nsConf s c w : p1Conf3) : S2 × S2 × S2) = p1nsTri s c w := by
  rw [p1nsConf, dif_pos h]

lemma p1nsConf_eq (s : Fin 3) (c : p1Conf3) {w : Fin 3 → E2} {p : p1Conf3}
    (h : p1Pt p = p1nstEvG s c w) : p1nsConf s c w = p := by
  have ht : p1nsTri s c w = (p : S2 × S2 × S2) := by
    rw [p1nsTri, ← h]; rfl
  have hm : p1nsTri s c w ∈ p1Conf3 := by rw [ht]; exact p.2
  exact Subtype.ext ((p1nsConf_val s c hm).trans ht)

lemma isOpen_p1nsTri (s : Fin 3) (c : p1Conf3) :
    IsOpen {w : Fin 3 → E2 | p1nsTri s c w ∈ p1Conf3} := by
  have hc : Continuous (p1nsTri s c) := by
    have h := (contMDiff_p1nstEvG s c).continuous
    exact (continuous_apply 0 |>.comp h).prodMk
      ((continuous_apply 1 |>.comp h).prodMk (continuous_apply 2 |>.comp h))
  exact p1Conf3.isOpen.preimage hc

lemma contMDiff_p1nstEvG_i (s : Fin 3) (c : p1Conf3) (i : Fin 3) :
    ContMDiff 𝓘(ℝ, Fin 3 → E2) 𝓘(ℝ, E2) ∞ fun w => p1nstEvG s c w i := by
  have hp : ContMDiff 𝓘(ℝ, Fin 3 → E2) 𝓘(ℝ, E2) ∞ fun w : Fin 3 → E2 => w i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => E2) i).contDiff.contMDiff
  exact (contMDiff_p1Mob_left c).comp
    ((p1cev_contMDiff_ex (p1NFold ((p1NDom0 s).marked i))).comp hp)

/-- **`w ↦ p(w)` is `C^∞` into `Conf₃`** where the triple of values is in `Conf₃`. -/
theorem contMDiffAt_p1nsConf (s : Fin 3) (c : p1Conf3) {w : Fin 3 → E2}
    (h : p1nsTri s c w ∈ p1Conf3) :
    ContMDiffAt 𝓘(ℝ, Fin 3 → E2) p1I3 ∞ (p1nsConf s c) w := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hv : ContMDiffAt 𝓘(ℝ, Fin 3 → E2) p1I3 ∞ (p1nsTri s c) w :=
    ((contMDiff_p1nstEvG_i s c 0).contMDiffAt).prodMk
      (((contMDiff_p1nstEvG_i s c 1).contMDiffAt).prodMk
        ((contMDiff_p1nstEvG_i s c 2).contMDiffAt))
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_p1nsTri s c).mem_nhds h] with w' hw'
  exact p1nsConf_val s c hw'

end Conf

/-! ## 3. The point `(a, p, x, A, Z)` -/

section Data

variable (s : Fin 3) (c : p1Conf3) (z : S2) (ε : ℝ)

/-- **The point `(a, p, x, A, Z)` read from a point of the coefficients** in the disc of centre
`z` and scale `ε`. -/
def p1nsData (P : P1nsPS) : ℂ × p1Conf3 × E2 × E3 × E2 :=
  ((p1nsEnc.symm (p1nsLamOf P)).1, p1nsConf s c (p1nsEnc.symm (p1nsLamOf P)).2,
    p1nsPl z ε (p1nsPtOf P), p1nsAOf P, p1nsZOf P)

/-- The open set of the parameters where `0 < |a| < 1/2` and the triple is in `Conf₃`. -/
def p1nsLamU : Set (Fin 8 → ℝ) :=
  {l | (p1nsEnc.symm l).1 ∈ t4kΛ ∧ p1nsTri s c (p1nsEnc.symm l).2 ∈ p1Conf3}

lemma isOpen_p1nsLamU : IsOpen (p1nsLamU s c) := by
  have h1 : Continuous fun l : Fin 8 → ℝ => (p1nsEnc.symm l).1 :=
    continuous_fst.comp p1nsEnc.symm.continuous
  have h2 : Continuous fun l : Fin 8 → ℝ => (p1nsEnc.symm l).2 :=
    continuous_snd.comp p1nsEnc.symm.continuous
  exact (isOpen_t4kΛ.preimage h1).inter ((isOpen_p1nsTri s c).preimage h2)

/-- **The point `(a, p, x, A, Z)` is `C^∞`** in the point of the coefficients, where the
parameters lie in `p1nsLamU`. -/
theorem contMDiffAt_p1nsData {P : P1nsPS} (hP : p1nsLamOf P ∈ p1nsLamU s c) :
    ContMDiffAt 𝓘(ℝ, P1nsPS) p1nsIM ∞ (p1nsData s c z ε) P := by
  have hdec : ContDiff ℝ ∞ fun P : P1nsPS => p1nsEnc.symm (p1nsLamOf P) :=
    p1nsEnc.symm.contDiff.comp p1nsLamOf.contDiff
  have ha : ContMDiffAt 𝓘(ℝ, P1nsPS) 𝓘(ℝ, ℂ) ∞
      (fun P : P1nsPS => (p1nsEnc.symm (p1nsLamOf P)).1) P :=
    (contDiff_fst.comp hdec).contMDiff.contMDiffAt
  have hw : ContMDiffAt 𝓘(ℝ, P1nsPS) 𝓘(ℝ, Fin 3 → E2) ∞
      (fun P : P1nsPS => (p1nsEnc.symm (p1nsLamOf P)).2) P :=
    (contDiff_snd.comp hdec).contMDiff.contMDiffAt
  have hP2 : p1nsTri s c (p1nsEnc.symm (p1nsLamOf P)).2 ∈ p1Conf3 := hP.2
  have hp : ContMDiffAt 𝓘(ℝ, P1nsPS) p1I3 ∞
      (fun P : P1nsPS => p1nsConf s c (p1nsEnc.symm (p1nsLamOf P)).2) P :=
    ContMDiffAt.comp (g := p1nsConf s c)
      (f := fun P : P1nsPS => (p1nsEnc.symm (p1nsLamOf P)).2) P
      (contMDiffAt_p1nsConf s c hP2) hw
  have hx : ContMDiffAt 𝓘(ℝ, P1nsPS) 𝓘(ℝ, E2) ∞
      (fun P : P1nsPS => p1nsPl z ε (p1nsPtOf P)) P :=
    ((contDiff_p1nsPl z ε).comp p1nsPtOf.contDiff).contMDiff.contMDiffAt
  have hA : ContMDiffAt 𝓘(ℝ, P1nsPS) 𝓘(ℝ, E3) ∞ (fun P : P1nsPS => p1nsAOf P) P :=
    p1nsAOf.contDiff.contMDiff.contMDiffAt
  have hZ : ContMDiffAt 𝓘(ℝ, P1nsPS) 𝓘(ℝ, E2) ∞ (fun P : P1nsPS => p1nsZOf P) P :=
    p1nsZOf.contDiff.contMDiff.contMDiffAt
  exact ha.prodMk (hp.prodMk (hx.prodMk (hA.prodMk hZ)))

end Data

/-! ## 4. The blended point and the inner product -/

section KE

variable (s : Fin 3) (c : p1Conf3) (z : S2)

/-- The blended point `K = p1nsKE` at a point `(a, p, x, A, Z)`. -/
def p1nsKEd (q : ℂ × p1Conf3 × E2 × E3 × E2) : E3 :=
  p1nsKE stdCutoff q.1 (p1nsThf s (q.1, (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1)) q.2.2.2.1
    q.2.2.2.2

/-- The inner product `⟪ι y, Y⟫` at a point `(a, p, x, A, Z)`, `y = ψ_z⁻¹(x)`. -/
def p1nsInd (q : ℂ × p1Conf3 × E2 × E3 × E2) : ℝ :=
  inner ℝ (s2Inc z q.2.2.1) ((p1nsYf stdCutoff s c z q : S2) : E3)

theorem contMDiffAt_p1nsKEd {q : ℂ × p1Conf3 × E2 × E3 × E2} (ha : q.1 ∈ t4kΛ) :
    ContMDiffAt p1nsIM 𝓘(ℝ, E3) ∞ (p1nsKEd s z) q := by
  have hx : ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞ (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => q.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q contMDiffAt_snd)
  have hy : ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1) q :=
    (contMDiff_s2_symm z).contMDiffAt.comp q hx
  have hpair : ContMDiffAt p1nsIM (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => (q.1, (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1)) q :=
    contMDiffAt_fst.prodMk hy
  have hth : ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 =>
        p1nsThf s (q.1, (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1)) q :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (g := p1nsThf s) q
      (contMDiffAt_p1nsThf s ha _) hpair
  have hA : ContMDiffAt p1nsIM 𝓘(ℝ, E3) ∞ (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => q.2.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q contMDiffAt_snd))
  have hZ : ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞ (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => q.2.2.2.2) q :=
    contMDiffAt_snd.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q contMDiffAt_snd))
  have hin : ContMDiffAt p1nsIM (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 =>
        (q.1, p1nsThf s (q.1, (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1), q.2.2.2.1, q.2.2.2.2)) q :=
    contMDiffAt_fst.prodMk (hth.prodMk (hA.prodMk hZ))
  have hKE := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))))
    (g := fun q : ℂ × S2 × E3 × E2 => p1nsKE stdCutoff q.1 q.2.1 q.2.2.1 q.2.2.2) q
    (contMDiffAt_p1nsKE isCutoff_stdCutoff ha.1 _ _ _) hin
  exact hKE

theorem contMDiffAt_p1nsInd {q : ℂ × p1Conf3 × E2 × E3 × E2} (ha : q.1 ∈ t4kΛ)
    (hK : p1nsKEd s z q ≠ 0) : ContMDiffAt p1nsIM 𝓘(ℝ) ∞ (p1nsInd s c z) q := by
  have hx : ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞ (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => q.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q contMDiffAt_snd)
  have hi : ContMDiffAt p1nsIM 𝓘(ℝ, E3) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => s2Inc z q.2.2.1) q :=
    (contDiff_s2Inc z).contMDiff.contMDiffAt.comp q hx
  have hY : ContMDiffAt p1nsIM 𝓘(ℝ, E3) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => ((p1nsYf stdCutoff s c z q : S2) : E3)) q :=
    (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q
      (contMDiffAt_p1nsYf isCutoff_stdCutoff s c z ha hK)
  have hpr : ContMDiffAt p1nsIM 𝓘(ℝ, E3 × E3) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 =>
        (s2Inc z q.2.2.1, ((p1nsYf stdCutoff s c z q : S2) : E3))) q :=
    hi.prodMk_space hY
  have hinner : ContDiff ℝ ∞ fun w : E3 × E3 => inner ℝ w.1 w.2 :=
    contDiff_fst.inner ℝ contDiff_snd
  exact hinner.contMDiff.contMDiffAt.comp q hpr

end KE

/-! ## 5. The cut-offs and the coefficients -/

section Coef

/-- The cut-off of `|K|²`: `0` for `t ≤ 1/4`, `1` for `t ≥ 1/2`. -/
def p1nsRK (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1)

/-- The cut-off of the inner product: `0` for `t ≤ m`, `1` for `t ≥ 2m`. -/
def p1nsSig (m t : ℝ) : ℝ := Real.smoothTransition ((t - m) / m)

lemma contDiff_p1nsRK : ContDiff ℝ ∞ p1nsRK :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma contDiff_p1nsSig (m : ℝ) : ContDiff ℝ ∞ (p1nsSig m) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma p1nsRK_one {t : ℝ} (ht : 1 / 2 ≤ t) : p1nsRK t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma p1nsSig_one {m t : ℝ} (hm : 0 < m) (ht : 2 * m ≤ t) : p1nsSig m t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hm).2 (by linarith))

lemma tsupport_p1nsRK : tsupport p1nsRK ⊆ Ici (1 / 4) := by
  refine closure_minimal (fun t ht => ?_) isClosed_Ici
  rw [Function.mem_support] at ht
  by_contra h
  exact ht (Real.smoothTransition.zero_of_nonpos (by simp only [mem_Ici, not_le] at h; linarith))

lemma tsupport_p1nsSig {m : ℝ} (hm : 0 < m) : tsupport (p1nsSig m) ⊆ Ici m := by
  refine closure_minimal (fun t ht => ?_) isClosed_Ici
  rw [Function.mem_support] at ht
  by_contra h
  simp only [mem_Ici, not_le] at h
  exact ht (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    hm.le))

variable (s : Fin 3) (c : p1Conf3) (z : S2) (ε : ℝ) (ρ : (Fin 8 → ℝ) → ℝ) (m : ℝ)

/-- The factor of the coefficient after `χ(p)`. -/
def p1nsGt (k : Fin (Module.finrank ℝ E2)) (P : P1nsPS) : ℝ :=
  ρ (p1nsLamOf P) * (p1nsRK (‖p1nsKEd s z (p1nsData s c z ε P)‖ ^ 2) *
    (p1nsSig m (p1nsInd s c z (p1nsData s c z ε P)) *
      crd k (p1nsXiF stdCutoff s c z (p1nsData s c z ε P))))

/-- **The coefficient** in the disc of centre `z` and scale `ε`. -/
def p1nsG (k : Fin (Module.finrank ℝ E2)) (P : P1nsPS) : ℝ :=
  chiP (p1nsPtOf P) * p1nsGt s c z ε ρ m k P

lemma p1nsG_zero (k : Fin (Module.finrank ℝ E2)) : p1nsG s c z ε ρ m k 0 = 0 := by
  rw [p1nsG, map_zero, chiP_zero, zero_mul]

variable {ρ m}

/-- A function vanishing near the image of `P` under a continuous map vanishes near `P`. -/
lemma p1ns_eventually_zero {Y : Type} [TopologicalSpace Y] {f : P1nsPS → Y} {P : P1nsPS}
    (hf : ContinuousAt f P) {φ : Y → ℝ} (hφ : f P ∉ tsupport φ) (G : P1nsPS → ℝ) :
    (fun P => φ (f P) * G P) =ᶠ[𝓝 P] 0 := by
  have h := (notMem_tsupport_iff_eventuallyEq.1 hφ).comp_tendsto hf
  filter_upwards [h] with P' hP'
  change φ (f P') * G P' = 0
  rw [show φ (f P') = 0 from hP', zero_mul]

/-- **The coefficient is `C^∞`** for a smooth `ρ` supported in `p1nsLamU` and `m > 0`. -/
theorem contDiff_p1nsGt (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1nsLamU s c) (hm : 0 < m)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1nsGt s c z ε ρ m k) := by
  refine contDiff_iff_contDiffAt.2 fun P => ?_
  by_cases h1 : p1nsLamOf P ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ns_eventually_zero p1nsLamOf.continuous.continuousAt h1 _
  have hU := hρs h1
  have hD := contMDiffAt_p1nsData s c z ε hU
  have hK := (contMDiffAt_p1nsKEd s z hU.1).comp P hD
  have hKc : ContinuousAt (fun P => ‖p1nsKEd s z (p1nsData s c z ε P)‖ ^ 2) P :=
    (hK.continuousAt.norm).pow 2
  by_cases h2 : ‖p1nsKEd s z (p1nsData s c z ε P)‖ ^ 2 ∈ tsupport p1nsRK
  swap
  · have e := p1ns_eventually_zero hKc h2 (fun P => p1nsSig m (p1nsInd s c z
      (p1nsData s c z ε P)) * crd k (p1nsXiF stdCutoff s c z (p1nsData s c z ε P)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1nsGt]
    rw [show p1nsRK (‖p1nsKEd s z (p1nsData s c z ε P')‖ ^ 2) * _ = 0 from hP', mul_zero]
  have hK0 : p1nsKEd s z (p1nsData s c z ε P) ≠ 0 := by
    intro h0
    have := tsupport_p1nsRK h2
    rw [h0, norm_zero] at this
    norm_num at this
  have hI := (contMDiffAt_p1nsInd s c z hU.1 hK0).comp P hD
  by_cases h3 : p1nsInd s c z (p1nsData s c z ε P) ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ns_eventually_zero hI.continuousAt h3
      (fun P => crd k (p1nsXiF stdCutoff s c z (p1nsData s c z ε P)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1nsGt, show p1nsSig m (p1nsInd s c z (p1nsData s c z ε P')) * _ = 0 from hP',
      mul_zero, mul_zero]
  have hI0 : p1nsInd s c z (p1nsData s c z ε P) ≠ 0 :=
    (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hX := (contMDiffAt_p1nsXiF isCutoff_stdCutoff s c z hU.1 hK0 hI0).comp P hD
  have hXc : ContDiffAt ℝ ∞ (fun P => crd k (p1nsXiF stdCutoff s c z (p1nsData s c z ε P))) P :=
    (LinearMap.toContinuousLinearMap (crd k)).contDiff.contDiffAt.comp P
      (contMDiffAt_iff_contDiffAt.1 hX)
  have hρP : ContDiffAt ℝ ∞ (fun P => ρ (p1nsLamOf P)) P :=
    (hρ.comp p1nsLamOf.contDiff).contDiffAt
  have hKP : ContDiffAt ℝ ∞ (fun P => p1nsRK (‖p1nsKEd s z (p1nsData s c z ε P)‖ ^ 2)) P := by
    have hKd : ContDiffAt ℝ ∞ (fun P => p1nsKEd s z (p1nsData s c z ε P)) P :=
      contMDiffAt_iff_contDiffAt.1 hK
    exact contDiff_p1nsRK.contDiffAt.comp P ((hKd.norm_sq ℝ))
  have hIP : ContDiffAt ℝ ∞ (fun P => p1nsSig m (p1nsInd s c z (p1nsData s c z ε P))) P :=
    (contDiff_p1nsSig m).contDiffAt.comp P (contMDiffAt_iff_contDiffAt.1 hI)
  exact hρP.mul (hKP.mul (hIP.mul hXc))

theorem contDiff_p1nsG (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1nsLamU s c) (hm : 0 < m)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1nsG s c z ε ρ m k) :=
  (contDiff_chiP.comp p1nsPtOf.contDiff).mul (contDiff_p1nsGt s c z ε hρ hρs hm k)

/-- **The coefficients of the section part** as a `P1nsCoef`. -/
def p1nsCoefG (As : SectionAtlas (E := E2) sphere3 ncMU) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nsLamU s c) (hm : 0 < m) : P1nsCoef As 8 where
  g i k := p1nsG s c (As.center i) (As.ε i) ρ m k
  cd i k := contDiff_p1nsG s c (As.center i) (As.ε i) hρ hρs hm k
  g0 i k := p1nsG_zero s c (As.center i) (As.ε i) ρ m k

end Coef

end GWMemoir
