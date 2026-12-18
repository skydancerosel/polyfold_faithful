import GWMemoir.P1CSmTo12
import GWMemoir.P1TSmTo8

/-!
# The corner charts and the smooth chart: the coefficients of the section part

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12 and
Theorem 5.7 (the composition with smooth functions, pp. 107, 164–169) and Lemma 3.17 (p. 72),
for the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

As for the charts at `D₁₂₃` (`GWMemoir.P1TSmTo8`), the composition operator `p1nsF g` of
`GWMemoir.P1NSmTo5` evaluates coefficient functions at the point `(χ p, χ λ, rec v₁, rec v₂,
rec v₃)` of the disc `i`.  Here `λ = (a₁, a₂, w) ∈ ℝ¹⁰` (`GWMemoir.P1CSmTo12`), and the
coefficient is the pointwise reading `p1csXg` (`GWMemoir.P1CSmTo3`) at the point
`Θ_C(a₂)(ψ_z⁻¹ x)` of the glued sphere, multiplied by cut-offs:

  `g_{i,k}(P) = χ(p) · ρ(λ) · ρ_K(|K|²) · σ_m(⟪ι y, Y⟫) · e_k*(p1csXg(a₁, θ, p(w), x, A, Z₁, Z₂))`,

`p(w)` the triple of values `p1cevG κ τ w` as a point of `Conf₃` (`p1csConf`), `A`, `Z₁`, `Z₂`
the coordinates of the three sections.

* `p1csZ2Of`: the third section read in `ℝ²`;
* `p1csTri`, `p1csConf`, **`contMDiffAt_p1csConf`**: the triple of values as a point of `Conf₃`;
* `p1csData`: the point `(a₁, θ, p, x, A, Z₁, Z₂)`, `C^∞` where `0 < |a₁|, |a₂| < 1/2` and the
  triple is in `Conf₃` (`p1csLamU`, **`contMDiffAt_p1csData`**);
* `p1csInd`: `⟪ι y, Y⟫` at a point of the data;
* **`contDiff_p1csG`**, **`p1csCoefG`**: the coefficients as a `P1nsCoef`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The third section -/

section Read

/-- The third section, read in `ℝ²` through the first two coordinates of `ℝ³`. -/
def p1csZ2Of : P1tsPS →L[ℝ] E2 :=
  ∑ l : Fin (Module.finrank ℝ E2),
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ P1nsIx 10 => ℝ)
      (Sum.inr (Sum.inr (2, Fin.castLE p1ns_finrank_le l)))).smulRight (Module.finBasis ℝ E2 l)

lemma p1csZ2Of_eq (P : P1tsPS) {Z : E2}
    (h : ∀ l, P (Sum.inr (Sum.inr (2, l))) = crd l (p1nsI23 Z)) : p1csZ2Of P = Z := by
  simp only [p1csZ2Of, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, h]
  have e : ∀ l : Fin (Module.finrank ℝ E2),
      crd (Fin.castLE p1ns_finrank_le l : Fin (Module.finrank ℝ E3)) (p1nsI23 Z) = crd l Z :=
    fun l => crd_p1nsI23_castLE l Z
  simp only [e]
  exact (Module.finBasis ℝ E2).sum_repr Z

end Read

/-! ## 2. The triple of values as a point of `Conf₃` -/

section Conf

variable (κ : p1Conf3) (τ : Equiv.Perm (Fin 3))

/-- The triple `p1cevG κ τ w` in `(S²)³`. -/
def p1csTri (w : Fin 3 → E2) : S2 × S2 × S2 :=
  (p1cevG κ τ w 0, p1cevG κ τ w 1, p1cevG κ τ w 2)

open Classical in
/-- **The triple of values as a point of `Conf₃`** (the standard triple where two coincide). -/
def p1csConf (w : Fin 3 → E2) : p1Conf3 :=
  if h : p1csTri κ τ w ∈ p1Conf3 then ⟨_, h⟩ else p1Std

lemma p1csConf_val {w : Fin 3 → E2} (h : p1csTri κ τ w ∈ p1Conf3) :
    ((p1csConf κ τ w : p1Conf3) : S2 × S2 × S2) = p1csTri κ τ w := by
  rw [p1csConf, dif_pos h]

lemma p1csTri_mem {w : Fin 3 → E2} {p : p1Conf3} (h : p1Pt p = p1cevG κ τ w) :
    p1csTri κ τ w ∈ p1Conf3 := by
  have ht : p1csTri κ τ w = (p : S2 × S2 × S2) := by
    rw [p1csTri, ← h]; rfl
  rw [ht]
  exact p.2

lemma p1csConf_eq {w : Fin 3 → E2} {p : p1Conf3} (h : p1Pt p = p1cevG κ τ w) :
    p1csConf κ τ w = p := by
  have ht : p1csTri κ τ w = (p : S2 × S2 × S2) := by
    rw [p1csTri, ← h]; rfl
  exact Subtype.ext ((p1csConf_val κ τ (p1csTri_mem κ τ h)).trans ht)

/-- The three values of `p1csConf` where the triple is in `Conf₃`. -/
lemma p1Pt_p1csConf {w : Fin 3 → E2} (h : p1csTri κ τ w ∈ p1Conf3) :
    p1Pt (p1csConf κ τ w) = p1cevG κ τ w := by
  have hv := p1csConf_val κ τ h
  funext i
  fin_cases i
  · exact congrArg Prod.fst hv
  · exact congrArg (fun x : S2 × S2 × S2 => x.2.1) hv
  · exact congrArg (fun x : S2 × S2 × S2 => x.2.2) hv

lemma contMDiff_p1cevG_i (i : Fin 3) :
    ContMDiff 𝓘(ℝ, Fin 3 → E2) 𝓘(ℝ, E2) ∞ fun w => p1cevG κ τ w i := by
  have hp : ContMDiff 𝓘(ℝ, Fin 3 → E2) 𝓘(ℝ, E2) ∞ fun w : Fin 3 → E2 => w i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => E2) i).contDiff.contMDiff
  exact (contMDiff_p1Mob_left κ).comp
    ((p1cev_contMDiff_ex (ntCentre3.fold (p1cevPt τ i))).comp hp)

lemma continuous_p1csTri : Continuous (p1csTri κ τ) :=
  (contMDiff_p1cevG_i κ τ 0).continuous.prodMk
    ((contMDiff_p1cevG_i κ τ 1).continuous.prodMk (contMDiff_p1cevG_i κ τ 2).continuous)

lemma isOpen_p1csTri : IsOpen {w : Fin 3 → E2 | p1csTri κ τ w ∈ p1Conf3} :=
  p1Conf3.isOpen.preimage (continuous_p1csTri κ τ)

/-- **`w ↦ p(w)` is `C^∞` into `Conf₃`** where the triple of values is in `Conf₃`. -/
theorem contMDiffAt_p1csConf {w : Fin 3 → E2} (h : p1csTri κ τ w ∈ p1Conf3) :
    ContMDiffAt 𝓘(ℝ, Fin 3 → E2) p1I3 ∞ (p1csConf κ τ) w := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hv : ContMDiffAt 𝓘(ℝ, Fin 3 → E2) p1I3 ∞ (p1csTri κ τ) w :=
    ((contMDiff_p1cevG_i κ τ 0).contMDiffAt).prodMk
      (((contMDiff_p1cevG_i κ τ 1).contMDiffAt).prodMk ((contMDiff_p1cevG_i κ τ 2).contMDiffAt))
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_p1csTri κ τ).mem_nhds h] with w' hw'
  exact p1csConf_val κ τ hw'

end Conf

/-! ## 3. The point `(a₁, θ, p, x, A, Z₁, Z₂)` -/

section Data

variable (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) (z : S2) (ε : ℝ)

/-- **The point `(a₁, θ, p, x, A, Z₁, Z₂)` read from a point of the coefficients** in the disc
of centre `z` and scale `ε`: `(a₁, a₂, w)` from the parameters, `x = place(p)`,
`θ = Θ_C(a₂)(ψ_z⁻¹ x)`, `p = p(w)`. -/
def p1csData (P : P1tsPS) : P1csGD :=
  ((p1csEnc.symm (p1tsLamOf P)).1.1,
    p1csTh τ (p1csEnc.symm (p1tsLamOf P)).1.2
      ((extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε (p1tsPtOf P))),
    p1csConf κ τ (p1csEnc.symm (p1tsLamOf P)).2,
    p1nsPl z ε (p1tsPtOf P), p1tsAOf P, p1tsZOf P, p1csZ2Of P)

/-- The open set of the parameters where `0 < |a₁|, |a₂| < 1/2` and the triple is in `Conf₃`. -/
def p1csLamU : Set (Fin 10 → ℝ) :=
  {L | (p1csEnc.symm L).1.1 ∈ t4kΛ ∧ (p1csEnc.symm L).1.2 ∈ t4kΛ ∧
    p1csTri κ τ (p1csEnc.symm L).2 ∈ p1Conf3}

lemma isOpen_p1csLamU : IsOpen (p1csLamU κ τ) := by
  have h0 : Continuous fun L : Fin 10 → ℝ => p1csEnc.symm L := p1csEnc.symm.continuous
  have h1 : Continuous fun L : Fin 10 → ℝ => (p1csEnc.symm L).1.1 :=
    continuous_fst.comp (continuous_fst.comp h0)
  have h2 : Continuous fun L : Fin 10 → ℝ => (p1csEnc.symm L).1.2 :=
    continuous_snd.comp (continuous_fst.comp h0)
  have h3 : Continuous fun L : Fin 10 → ℝ => (p1csEnc.symm L).2 := continuous_snd.comp h0
  exact (isOpen_t4kΛ.preimage h1).inter ((isOpen_t4kΛ.preimage h2).inter
    ((isOpen_p1csTri κ τ).preimage h3))

/-- **The point `(a₁, θ, p, x, A, Z₁, Z₂)` is `C^∞`** in the point of the coefficients, where
the parameters lie in `p1csLamU`. -/
theorem contMDiffAt_p1csData {P : P1tsPS} (hP : p1tsLamOf P ∈ p1csLamU κ τ) :
    ContMDiffAt 𝓘(ℝ, P1tsPS) p1csGM ∞ (p1csData κ τ z ε) P := by
  have hdec : ContDiff ℝ ∞ fun P : P1tsPS => p1csEnc.symm (p1tsLamOf P) :=
    p1csEnc.symm.contDiff.comp p1tsLamOf.contDiff
  have ha : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, ℂ) ∞
      (fun P : P1tsPS => (p1csEnc.symm (p1tsLamOf P)).1.1) P :=
    (contDiff_fst.comp (contDiff_fst.comp hdec)).contMDiff.contMDiffAt
  have ha₂ : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, ℂ) ∞
      (fun P : P1tsPS => (p1csEnc.symm (p1tsLamOf P)).1.2) P :=
    (contDiff_snd.comp (contDiff_fst.comp hdec)).contMDiff.contMDiffAt
  have hw : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, Fin 3 → E2) ∞
      (fun P : P1tsPS => (p1csEnc.symm (p1tsLamOf P)).2) P :=
    (contDiff_snd.comp hdec).contMDiff.contMDiffAt
  have hp : ContMDiffAt 𝓘(ℝ, P1tsPS) p1I3 ∞
      (fun P : P1tsPS => p1csConf κ τ (p1csEnc.symm (p1tsLamOf P)).2) P :=
    ContMDiffAt.comp (g := p1csConf κ τ)
      (f := fun P : P1tsPS => (p1csEnc.symm (p1tsLamOf P)).2) P
      (contMDiffAt_p1csConf κ τ hP.2.2) hw
  have hx : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, E2) ∞
      (fun P : P1tsPS => p1nsPl z ε (p1tsPtOf P)) P :=
    ((contDiff_p1nsPl z ε).comp p1tsPtOf.contDiff).contMDiff.contMDiffAt
  have hy : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, E2) ∞
      (fun P : P1tsPS => (extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε (p1tsPtOf P))) P :=
    (contMDiff_s2_symm z).contMDiffAt.comp P hx
  have hin : ContMDiffAt 𝓘(ℝ, P1tsPS) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
      (fun P : P1tsPS => ((p1csEnc.symm (p1tsLamOf P)).1.2,
        (extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε (p1tsPtOf P)))) P :=
    ha₂.prodMk hy
  have hm := contMDiffAt_p1csMobW τ (a := (p1csEnc.symm (p1tsLamOf P)).1.2) hP.2.1
    ((extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε (p1tsPtOf P)))
  have hθ : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, E2) ∞
      ((fun q : ℂ × S2 => p1Mob (p1csW τ q.1) q.2) ∘ fun P : P1tsPS =>
        ((p1csEnc.symm (p1tsLamOf P)).1.2,
          (extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε (p1tsPtOf P)))) P :=
    ContMDiffAt.comp P hm hin
  have hA : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, E3) ∞ (fun P : P1tsPS => p1tsAOf P) P :=
    p1tsAOf.contDiff.contMDiff.contMDiffAt
  have hZ : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, E2) ∞ (fun P : P1tsPS => p1tsZOf P) P :=
    p1tsZOf.contDiff.contMDiff.contMDiffAt
  have hZ2 : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, E2) ∞ (fun P : P1tsPS => p1csZ2Of P) P :=
    p1csZ2Of.contDiff.contMDiff.contMDiffAt
  have h := ha.prodMk (hθ.prodMk (hp.prodMk (hx.prodMk (hA.prodMk (hZ.prodMk hZ2)))))
  exact h

end Data

/-! ## 4. The blended point and the inner product -/

section KE

/-- The inner product `⟪ι y, Y⟫` at a point `(a₁, θ, p, x, A, Z₁, Z₂)`, `y = ψ_z⁻¹(x)`. -/
def p1csInd (κ : p1Conf3) (z : S2) (q : P1csGD) : ℝ :=
  inner ℝ (s2Inc z q.2.2.2.1) ((p1csYg stdCutoff κ q : S2) : E3)

theorem contMDiffAt_p1csKd {q : P1csGD} (ha : q.1 ∈ t4kΛ) :
    ContMDiffAt p1csGM 𝓘(ℝ, E3) ∞ (p1csKd stdCutoff) q := by
  have hθ : ContMDiffAt p1csGM 𝓘(ℝ, E2) ∞ (fun q : P1csGD => q.2.1) q :=
    contMDiffAt_fst.comp q contMDiffAt_snd
  have hA : ContMDiffAt p1csGM 𝓘(ℝ, E3) ∞ (fun q : P1csGD => q.2.2.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q
      (contMDiffAt_snd.comp q contMDiffAt_snd)))
  have hZ1 : ContMDiffAt p1csGM 𝓘(ℝ, E2) ∞ (fun q : P1csGD => q.2.2.2.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q
      (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q contMDiffAt_snd))))
  have hZ2 : ContMDiffAt p1csGM 𝓘(ℝ, E2) ∞ (fun q : P1csGD => q.2.2.2.2.2.2) q :=
    contMDiffAt_snd.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q
      (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q contMDiffAt_snd))))
  have hin : ContMDiffAt p1csGM (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod
      (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))))) ∞
      (fun q : P1csGD => (q.1, q.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2)) q :=
    contMDiffAt_fst.prodMk (hθ.prodMk (hA.prodMk (hZ1.prodMk hZ2)))
  have hKE := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod
      (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))))
    (g := fun q : ℂ × S2 × E3 × E2 × E2 => p1csKE stdCutoff q.1 q.2.1 q.2.2.1 q.2.2.2.1
      q.2.2.2.2) q (contMDiffAt_p1csKE isCutoff_stdCutoff ha _ _ _ _) hin
  exact hKE

theorem contMDiffAt_p1csInd (κ : p1Conf3) (z : S2) {q : P1csGD} (ha : q.1 ∈ t4kΛ)
    (hK : p1csKd stdCutoff q ≠ 0) : ContMDiffAt p1csGM 𝓘(ℝ) ∞ (p1csInd κ z) q := by
  have hx : ContMDiffAt p1csGM 𝓘(ℝ, E2) ∞ (fun q : P1csGD => q.2.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q contMDiffAt_snd))
  have hi : ContMDiffAt p1csGM 𝓘(ℝ, E3) ∞ (fun q : P1csGD => s2Inc z q.2.2.2.1) q :=
    (contDiff_s2Inc z).contMDiff.contMDiffAt.comp q hx
  have hY : ContMDiffAt p1csGM 𝓘(ℝ, E3) ∞
      (fun q : P1csGD => ((p1csYg stdCutoff κ q : S2) : E3)) q :=
    (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q
      (contMDiffAt_p1csYg isCutoff_stdCutoff κ ha hK)
  have hpr : ContMDiffAt p1csGM 𝓘(ℝ, E3 × E3) ∞
      (fun q : P1csGD => (s2Inc z q.2.2.2.1, ((p1csYg stdCutoff κ q : S2) : E3))) q :=
    hi.prodMk_space hY
  have hinner : ContDiff ℝ ∞ fun w : E3 × E3 => inner ℝ w.1 w.2 :=
    contDiff_fst.inner ℝ contDiff_snd
  exact hinner.contMDiff.contMDiffAt.comp q hpr

end KE

/-! ## 5. The coefficients -/

section Coef

variable (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) (z : S2) (ε : ℝ) (ρ : (Fin 10 → ℝ) → ℝ)
  (m : ℝ)

/-- The factor of the coefficient after `χ(p)`. -/
def p1csGt (k : Fin (Module.finrank ℝ E2)) (P : P1tsPS) : ℝ :=
  ρ (p1tsLamOf P) * (p1nsRK (‖p1csKd stdCutoff (p1csData κ τ z ε P)‖ ^ 2) *
    (p1nsSig m (p1csInd κ z (p1csData κ τ z ε P)) *
      crd k (p1csXg stdCutoff κ z (p1csData κ τ z ε P))))

/-- **The coefficient** in the disc of centre `z` and scale `ε`. -/
def p1csG (k : Fin (Module.finrank ℝ E2)) (P : P1tsPS) : ℝ :=
  chiP (p1tsPtOf P) * p1csGt κ τ z ε ρ m k P

lemma p1csG_zero (k : Fin (Module.finrank ℝ E2)) : p1csG κ τ z ε ρ m k 0 = 0 := by
  rw [p1csG, map_zero, chiP_zero, zero_mul]

variable {ρ m}

/-- **The coefficient is `C^∞`** for a smooth `ρ` supported in `p1csLamU` and `m > 0`. -/
theorem contDiff_p1csGt (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1csLamU κ τ) (hm : 0 < m)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1csGt κ τ z ε ρ m k) := by
  refine contDiff_iff_contDiffAt.2 fun P => ?_
  by_cases h1 : p1tsLamOf P ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ts_eventually_zero p1tsLamOf.continuous.continuousAt h1 _
  have hU := hρs h1
  have hD := contMDiffAt_p1csData κ τ z ε hU
  have hK := (contMDiffAt_p1csKd (q := p1csData κ τ z ε P) hU.1).comp P hD
  have hKc : ContinuousAt (fun P => ‖p1csKd stdCutoff (p1csData κ τ z ε P)‖ ^ 2) P :=
    (hK.continuousAt.norm).pow 2
  by_cases h2 : ‖p1csKd stdCutoff (p1csData κ τ z ε P)‖ ^ 2 ∈ tsupport p1nsRK
  swap
  · have e := p1ts_eventually_zero hKc h2 (fun P => p1nsSig m (p1csInd κ z
      (p1csData κ τ z ε P)) * crd k (p1csXg stdCutoff κ z (p1csData κ τ z ε P)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1csGt]
    rw [show p1nsRK (‖p1csKd stdCutoff (p1csData κ τ z ε P')‖ ^ 2) * _ = 0 from hP', mul_zero]
  have hK0 : p1csKd stdCutoff (p1csData κ τ z ε P) ≠ 0 := by
    intro h0
    have := tsupport_p1nsRK h2
    rw [h0, norm_zero] at this
    norm_num at this
  have hI := (contMDiffAt_p1csInd κ z (q := p1csData κ τ z ε P) hU.1 hK0).comp P hD
  by_cases h3 : p1csInd κ z (p1csData κ τ z ε P) ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ts_eventually_zero hI.continuousAt h3
      (fun P => crd k (p1csXg stdCutoff κ z (p1csData κ τ z ε P)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1csGt, show p1nsSig m (p1csInd κ z (p1csData κ τ z ε P')) * _ = 0 from hP',
      mul_zero, mul_zero]
  have hI0 : p1csInd κ z (p1csData κ τ z ε P) ≠ 0 :=
    (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hX := (contMDiffAt_p1csXg isCutoff_stdCutoff κ z (q := p1csData κ τ z ε P) hU.1 hK0
    hI0).comp P hD
  have hXc : ContDiffAt ℝ ∞
      (fun P => crd k (p1csXg stdCutoff κ z (p1csData κ τ z ε P))) P :=
    (LinearMap.toContinuousLinearMap (crd k)).contDiff.contDiffAt.comp P
      (contMDiffAt_iff_contDiffAt.1 hX)
  have hρP : ContDiffAt ℝ ∞ (fun P => ρ (p1tsLamOf P)) P :=
    (hρ.comp p1tsLamOf.contDiff).contDiffAt
  have hKP : ContDiffAt ℝ ∞
      (fun P => p1nsRK (‖p1csKd stdCutoff (p1csData κ τ z ε P)‖ ^ 2)) P := by
    have hKd : ContDiffAt ℝ ∞ (fun P => p1csKd stdCutoff (p1csData κ τ z ε P)) P :=
      contMDiffAt_iff_contDiffAt.1 hK
    exact contDiff_p1nsRK.contDiffAt.comp P ((hKd.norm_sq ℝ))
  have hIP : ContDiffAt ℝ ∞ (fun P => p1nsSig m (p1csInd κ z (p1csData κ τ z ε P))) P :=
    (contDiff_p1nsSig m).contDiffAt.comp P (contMDiffAt_iff_contDiffAt.1 hI)
  exact hρP.mul (hKP.mul (hIP.mul hXc))

theorem contDiff_p1csG (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1csLamU κ τ) (hm : 0 < m)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1csG κ τ z ε ρ m k) :=
  (contDiff_chiP.comp p1tsPtOf.contDiff).mul (contDiff_p1csGt κ τ z ε hρ hρs hm k)

/-- **The coefficients of the section part** as a `P1nsCoef` with `d = 10`. -/
def p1csCoefG (As : SectionAtlas (E := E2) sphere3 ncMU) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1csLamU κ τ) (hm : 0 < m) : P1nsCoef As 10 where
  g i k := p1csG κ τ (As.center i) (As.ε i) ρ m k
  cd i k := contDiff_p1csG κ τ (As.center i) (As.ε i) hρ hρs hm k
  g0 i k := p1csG_zero κ τ (As.center i) (As.ε i) ρ m k

end Coef

end GWMemoir
