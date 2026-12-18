import GWMemoir.P1TSmTo7

/-!
# The charts at `D₁₂₃` and the smooth chart: the coefficients of the section part

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12 and
Theorem 5.7 (the composition with smooth functions, pp. 107, 164–169) and Lemma 3.17 (p. 72),
for the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`.

The composition operator `p1nsF g` of `GWMemoir.P1NSmTo5` evaluates coefficient functions
`g_{i,k}` at the point `(χ p, χ λ, rec v₁, rec v₂, rec v₃)` of the disc `i`.  Here, with `d = 10`
parameters `λ = (a, λ, w)` (`GWMemoir.P1TSmTo7`), the coefficients are the pointwise reading
`p1tsXg` of the section part of the chart map (`GWMemoir.P1TSmTo6`) at the point
`θ = Θ_T(a, κ₀ + λ)(ψ_z⁻¹ x)` of the glued sphere, multiplied by cut-offs which make them smooth
on all of the space of points and vanish at `0`:

  `g_{i,k}(P) = χ(p) · ρ(λ) · ρ_K(|K|²) · σ_m(⟪ι y, Y⟫) · e_k*(p1tsXg(a, θ, p(w), x, A, Z))`,

with `x = place_i(p)`, `p(w)` the triple of values `p1tstG c w` as a point of `Conf₃`
(`p1tsConf`), `A`, `Z` the coordinates of the first two sections, `K = p1nsKE a θ A Z` and `Y`
the normalized point (`p1tsYg`).

* `p1tsPtOf`, `p1tsLamOf`, `p1tsAOf`, `p1tsZOf`: the readings, continuous linear maps;
* `p1tsConf`, `contMDiffAt_p1tsConf`, `p1tsConf_eq`: the triple of values as a point of `Conf₃`;
* `p1tsData`: the point `(a, θ, p, x, A, Z)`, `C^∞` where `0 < |a| < 1/2`, `P1TripLam l κ` and the
  triple is in `Conf₃` (`p1tsLamU`, **`contMDiffAt_p1tsData`**);
* `p1tsKEd`, `p1tsInd`: `K` and `⟪ι y, Y⟫` at a point `(a, θ, p, x, A, Z)`, `C^∞` where they are
  needed;
* **`contDiff_p1tsG`**: the coefficient is `C^∞` for every smooth `ρ` supported in `p1tsLamU`;
  **`p1tsCoefG`**: the coefficients as a `P1nsCoef` (they vanish at `0`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The point space of the coefficients with `d = 10`. -/
abbrev P1tsPS := Fin 2 ⊕ P1nsIx 10 → ℝ

/-! ## 1. Readings -/

section Read

/-- The strip point `p` of a point of the coefficients. -/
def p1tsPtOf : P1tsPS →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj (Sum.inl 0)).prod (ContinuousLinearMap.proj (Sum.inl 1))

/-- The parameters `λ ∈ ℝ¹⁰`. -/
def p1tsLamOf : P1tsPS →L[ℝ] (Fin 10 → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inr (Sum.inl j))

/-- The first section, read in `ℝ³`. -/
def p1tsAOf : P1tsPS →L[ℝ] E3 :=
  ∑ l : Fin (Module.finrank ℝ E3),
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ P1nsIx 10 => ℝ)
      (Sum.inr (Sum.inr (0, l)))).smulRight (Module.finBasis ℝ E3 l)

/-- The second section, read in `ℝ²` through the first two coordinates of `ℝ³`. -/
def p1tsZOf : P1tsPS →L[ℝ] E2 :=
  ∑ l : Fin (Module.finrank ℝ E2),
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ P1nsIx 10 => ℝ)
      (Sum.inr (Sum.inr (1, Fin.castLE p1ns_finrank_le l)))).smulRight (Module.finBasis ℝ E2 l)

lemma p1tsAOf_eq (P : P1tsPS) {A : E3}
    (h : ∀ l, P (Sum.inr (Sum.inr (0, l))) = crd l A) : p1tsAOf P = A := by
  simp only [p1tsAOf, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, h]
  exact (Module.finBasis ℝ E3).sum_repr A

lemma p1tsZOf_eq (P : P1tsPS) {Z : E2}
    (h : ∀ l, P (Sum.inr (Sum.inr (1, l))) = crd l (p1nsI23 Z)) : p1tsZOf P = Z := by
  simp only [p1tsZOf, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, h]
  have e : ∀ l : Fin (Module.finrank ℝ E2),
      crd (Fin.castLE p1ns_finrank_le l : Fin (Module.finrank ℝ E3)) (p1nsI23 Z) = crd l Z :=
    fun l => crd_p1nsI23_castLE l Z
  simp only [e]
  exact (Module.finBasis ℝ E2).sum_repr Z

end Read

/-! ## 2. The triple of values as a point of `Conf₃` -/

section Conf

/-- The triple `p1tstG c w` in `(S²)³`. -/
def p1tsTri (c : p1Conf3) (w : E2 × E2 × E2) : S2 × S2 × S2 :=
  (p1tstG c w 0, p1tstG c w 1, p1tstG c w 2)

open Classical in
/-- **The triple of values as a point of `Conf₃`** (the standard triple where two coincide). -/
def p1tsConf (c : p1Conf3) (w : E2 × E2 × E2) : p1Conf3 :=
  if h : p1tsTri c w ∈ p1Conf3 then ⟨_, h⟩ else p1Std

lemma p1tsConf_val (c : p1Conf3) {w : E2 × E2 × E2} (h : p1tsTri c w ∈ p1Conf3) :
    ((p1tsConf c w : p1Conf3) : S2 × S2 × S2) = p1tsTri c w := by
  rw [p1tsConf, dif_pos h]

lemma p1tsTri_mem (c : p1Conf3) {w : E2 × E2 × E2} {p : p1Conf3} (h : p1Pt p = p1tstG c w) :
    p1tsTri c w ∈ p1Conf3 := by
  have ht : p1tsTri c w = (p : S2 × S2 × S2) := by
    rw [p1tsTri, ← h]; rfl
  rw [ht]
  exact p.2

lemma p1tsConf_eq (c : p1Conf3) {w : E2 × E2 × E2} {p : p1Conf3} (h : p1Pt p = p1tstG c w) :
    p1tsConf c w = p := by
  have ht : p1tsTri c w = (p : S2 × S2 × S2) := by
    rw [p1tsTri, ← h]; rfl
  exact Subtype.ext ((p1tsConf_val c (p1tsTri_mem c h)).trans ht)

/-- The three values of `p1tsConf` where the triple is in `Conf₃`. -/
lemma p1Pt_p1tsConf (c : p1Conf3) {w : E2 × E2 × E2} (h : p1tsTri c w ∈ p1Conf3) :
    p1Pt (p1tsConf c w) = p1tstG c w := by
  have hv := p1tsConf_val c h
  funext i
  fin_cases i
  · exact congrArg Prod.fst hv
  · exact congrArg (fun x : S2 × S2 × S2 => x.2.1) hv
  · exact congrArg (fun x : S2 × S2 × S2 => x.2.2) hv

lemma contMDiff_p1tstG_i (c : p1Conf3) (i : Fin 3) :
    ContMDiff 𝓘(ℝ, E2 × E2 × E2) 𝓘(ℝ, E2) ∞ fun w => p1tstG c w i :=
  (contMDiff_p1Mob_left c).comp ((p1cev_contMDiff_ex (pt 2)).comp
    (p1tstPr i).contDiff.contMDiff)

lemma continuous_p1tsTri (c : p1Conf3) : Continuous (p1tsTri c) :=
  (contMDiff_p1tstG_i c 0).continuous.prodMk
    ((contMDiff_p1tstG_i c 1).continuous.prodMk (contMDiff_p1tstG_i c 2).continuous)

lemma isOpen_p1tsTri (c : p1Conf3) : IsOpen {w : E2 × E2 × E2 | p1tsTri c w ∈ p1Conf3} :=
  p1Conf3.isOpen.preimage (continuous_p1tsTri c)

/-- **`w ↦ p(w)` is `C^∞` into `Conf₃`** where the triple of values is in `Conf₃`. -/
theorem contMDiffAt_p1tsConf (c : p1Conf3) {w : E2 × E2 × E2} (h : p1tsTri c w ∈ p1Conf3) :
    ContMDiffAt 𝓘(ℝ, E2 × E2 × E2) p1I3 ∞ (p1tsConf c) w := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hv : ContMDiffAt 𝓘(ℝ, E2 × E2 × E2) p1I3 ∞ (p1tsTri c) w :=
    ((contMDiff_p1tstG_i c 0).contMDiffAt).prodMk
      (((contMDiff_p1tstG_i c 1).contMDiffAt).prodMk ((contMDiff_p1tstG_i c 2).contMDiffAt))
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_p1tsTri c).mem_nhds h] with w' hw'
  exact p1tsConf_val c hw'

end Conf

/-! ## 3. The point `(a, θ, p, x, A, Z)` -/

section Data

variable (l κ₀ : ℂ) (c : p1Conf3) (z : S2) (ε : ℝ)

/-- **The point `(a, θ, p, x, A, Z)` read from a point of the coefficients** in the disc of
centre `z` and scale `ε`: `(a, λ, w)` from the parameters, `x = place(p)`,
`θ = Θ_T(a, κ₀ + λ)(ψ_z⁻¹ x)`, `p = p(w)`. -/
def p1tsData (P : P1tsPS) : P1tsGD :=
  ((p1tsEnc.symm (p1tsLamOf P)).1.1,
    p1tsThf l ((p1tsEnc.symm (p1tsLamOf P)).1.1, κ₀ + (p1tsEnc.symm (p1tsLamOf P)).1.2,
      (extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε (p1tsPtOf P))),
    p1tsConf c (p1tsEnc.symm (p1tsLamOf P)).2,
    p1nsPl z ε (p1tsPtOf P), p1tsAOf P, p1tsZOf P)

/-- The open set of the parameters where `0 < |a| < 1/2`, `P1TripLam l (κ₀ + λ)` and the triple
is in `Conf₃`. -/
def p1tsLamU : Set (Fin 10 → ℝ) :=
  {L | (p1tsEnc.symm L).1.1 ∈ t4kΛ ∧ P1TripLam l (κ₀ + (p1tsEnc.symm L).1.2) ∧
    p1tsTri c (p1tsEnc.symm L).2 ∈ p1Conf3}

lemma isOpen_p1tsLamU : IsOpen (p1tsLamU l κ₀ c) := by
  have h0 : Continuous fun L : Fin 10 → ℝ => p1tsEnc.symm L := p1tsEnc.symm.continuous
  have h1 : Continuous fun L : Fin 10 → ℝ => (p1tsEnc.symm L).1.1 :=
    continuous_fst.comp (continuous_fst.comp h0)
  have h2 : Continuous fun L : Fin 10 → ℝ => κ₀ + (p1tsEnc.symm L).1.2 :=
    continuous_const.add (continuous_snd.comp (continuous_fst.comp h0))
  have h3 : Continuous fun L : Fin 10 → ℝ => (p1tsEnc.symm L).2 := continuous_snd.comp h0
  exact (isOpen_t4kΛ.preimage h1).inter (((p1cet_isOpen_lam l).preimage h2).inter
    ((isOpen_p1tsTri c).preimage h3))

/-- **The point `(a, θ, p, x, A, Z)` is `C^∞`** in the point of the coefficients, where the
parameters lie in `p1tsLamU`. -/
theorem contMDiffAt_p1tsData {P : P1tsPS} (hP : p1tsLamOf P ∈ p1tsLamU l κ₀ c) :
    ContMDiffAt 𝓘(ℝ, P1tsPS) p1tsGM ∞ (p1tsData l κ₀ c z ε) P := by
  have hdec : ContDiff ℝ ∞ fun P : P1tsPS => p1tsEnc.symm (p1tsLamOf P) :=
    p1tsEnc.symm.contDiff.comp p1tsLamOf.contDiff
  have ha : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, ℂ) ∞
      (fun P : P1tsPS => (p1tsEnc.symm (p1tsLamOf P)).1.1) P :=
    (contDiff_fst.comp (contDiff_fst.comp hdec)).contMDiff.contMDiffAt
  have hk : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, ℂ) ∞
      (fun P : P1tsPS => κ₀ + (p1tsEnc.symm (p1tsLamOf P)).1.2) P :=
    (contDiff_const.add (contDiff_snd.comp (contDiff_fst.comp hdec))).contMDiff.contMDiffAt
  have hw : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, E2 × E2 × E2) ∞
      (fun P : P1tsPS => (p1tsEnc.symm (p1tsLamOf P)).2) P :=
    (contDiff_snd.comp hdec).contMDiff.contMDiffAt
  have hp : ContMDiffAt 𝓘(ℝ, P1tsPS) p1I3 ∞
      (fun P : P1tsPS => p1tsConf c (p1tsEnc.symm (p1tsLamOf P)).2) P :=
    ContMDiffAt.comp (g := p1tsConf c)
      (f := fun P : P1tsPS => (p1tsEnc.symm (p1tsLamOf P)).2) P
      (contMDiffAt_p1tsConf c hP.2.2) hw
  have hx : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, E2) ∞
      (fun P : P1tsPS => p1nsPl z ε (p1tsPtOf P)) P :=
    ((contDiff_p1nsPl z ε).comp p1tsPtOf.contDiff).contMDiff.contMDiffAt
  have hy : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, E2) ∞
      (fun P : P1tsPS => (extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε (p1tsPtOf P))) P :=
    (contMDiff_s2_symm z).contMDiffAt.comp P hx
  have hin : ContMDiffAt 𝓘(ℝ, P1tsPS) (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) ∞
      (fun P : P1tsPS => ((p1tsEnc.symm (p1tsLamOf P)).1.1, κ₀ + (p1tsEnc.symm (p1tsLamOf P)).1.2,
        (extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε (p1tsPtOf P)))) P :=
    ha.prodMk (hk.prodMk hy)
  have hθ : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, E2) ∞
      (fun P : P1tsPS => p1tsThf l ((p1tsEnc.symm (p1tsLamOf P)).1.1,
        κ₀ + (p1tsEnc.symm (p1tsLamOf P)).1.2,
        (extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε (p1tsPtOf P)))) P :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) (g := p1tsThf l) P
      (contMDiffAt_p1tsThf l hP.1 hP.2.1 _) hin
  have hA : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, E3) ∞ (fun P : P1tsPS => p1tsAOf P) P :=
    p1tsAOf.contDiff.contMDiff.contMDiffAt
  have hZ : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, E2) ∞ (fun P : P1tsPS => p1tsZOf P) P :=
    p1tsZOf.contDiff.contMDiff.contMDiffAt
  exact ha.prodMk (hθ.prodMk (hp.prodMk (hx.prodMk (hA.prodMk hZ))))

end Data

/-! ## 4. The blended point and the inner product -/

section KE

/-- The blended point `K = p1nsKE a θ A Z` at a point `(a, θ, p, x, A, Z)`. -/
def p1tsKEd (q : P1tsGD) : E3 :=
  p1nsKE stdCutoff q.1 q.2.1 q.2.2.2.2.1 q.2.2.2.2.2

/-- The inner product `⟪ι y, Y⟫` at a point `(a, θ, p, x, A, Z)`, `y = ψ_z⁻¹(x)`. -/
def p1tsInd (c : p1Conf3) (z : S2) (q : P1tsGD) : ℝ :=
  inner ℝ (s2Inc z q.2.2.2.1) ((p1tsYg stdCutoff c q : S2) : E3)

theorem contMDiffAt_p1tsKEd {q : P1tsGD} (ha : q.1 ≠ 0) :
    ContMDiffAt p1tsGM 𝓘(ℝ, E3) ∞ p1tsKEd q := by
  have hθ : ContMDiffAt p1tsGM 𝓘(ℝ, E2) ∞ (fun q : P1tsGD => q.2.1) q :=
    contMDiffAt_fst.comp q contMDiffAt_snd
  have hA : ContMDiffAt p1tsGM 𝓘(ℝ, E3) ∞ (fun q : P1tsGD => q.2.2.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q
      (contMDiffAt_snd.comp q contMDiffAt_snd)))
  have hZ : ContMDiffAt p1tsGM 𝓘(ℝ, E2) ∞ (fun q : P1tsGD => q.2.2.2.2.2) q :=
    contMDiffAt_snd.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q
      (contMDiffAt_snd.comp q contMDiffAt_snd)))
  have hin : ContMDiffAt p1tsGM (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))) ∞
      (fun q : P1tsGD => (q.1, q.2.1, q.2.2.2.2.1, q.2.2.2.2.2)) q :=
    contMDiffAt_fst.prodMk (hθ.prodMk (hA.prodMk hZ))
  have hKE := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))))
    (g := fun q : ℂ × S2 × E3 × E2 => p1nsKE stdCutoff q.1 q.2.1 q.2.2.1 q.2.2.2) q
    (contMDiffAt_p1nsKE isCutoff_stdCutoff ha _ _ _) hin
  exact hKE

theorem contMDiffAt_p1tsInd (c : p1Conf3) (z : S2) {q : P1tsGD} (ha : q.1 ∈ t4kΛ)
    (hK : p1tsKEd q ≠ 0) : ContMDiffAt p1tsGM 𝓘(ℝ) ∞ (p1tsInd c z) q := by
  have hx : ContMDiffAt p1tsGM 𝓘(ℝ, E2) ∞ (fun q : P1tsGD => q.2.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q contMDiffAt_snd))
  have hi : ContMDiffAt p1tsGM 𝓘(ℝ, E3) ∞ (fun q : P1tsGD => s2Inc z q.2.2.2.1) q :=
    (contDiff_s2Inc z).contMDiff.contMDiffAt.comp q hx
  have hY : ContMDiffAt p1tsGM 𝓘(ℝ, E3) ∞
      (fun q : P1tsGD => ((p1tsYg stdCutoff c q : S2) : E3)) q :=
    (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q
      (contMDiffAt_p1tsYg isCutoff_stdCutoff c ha hK)
  have hpr : ContMDiffAt p1tsGM 𝓘(ℝ, E3 × E3) ∞
      (fun q : P1tsGD => (s2Inc z q.2.2.2.1, ((p1tsYg stdCutoff c q : S2) : E3))) q :=
    hi.prodMk_space hY
  have hinner : ContDiff ℝ ∞ fun w : E3 × E3 => inner ℝ w.1 w.2 :=
    contDiff_fst.inner ℝ contDiff_snd
  exact hinner.contMDiff.contMDiffAt.comp q hpr

end KE

/-! ## 5. The coefficients -/

section Coef

variable (l κ₀ : ℂ) (c : p1Conf3) (z : S2) (ε : ℝ) (ρ : (Fin 10 → ℝ) → ℝ) (m : ℝ)

/-- The factor of the coefficient after `χ(p)`. -/
def p1tsGt (k : Fin (Module.finrank ℝ E2)) (P : P1tsPS) : ℝ :=
  ρ (p1tsLamOf P) * (p1nsRK (‖p1tsKEd (p1tsData l κ₀ c z ε P)‖ ^ 2) *
    (p1nsSig m (p1tsInd c z (p1tsData l κ₀ c z ε P)) *
      crd k (p1tsXg stdCutoff c z (p1tsData l κ₀ c z ε P))))

/-- **The coefficient** in the disc of centre `z` and scale `ε`. -/
def p1tsG (k : Fin (Module.finrank ℝ E2)) (P : P1tsPS) : ℝ :=
  chiP (p1tsPtOf P) * p1tsGt l κ₀ c z ε ρ m k P

lemma p1tsG_zero (k : Fin (Module.finrank ℝ E2)) : p1tsG l κ₀ c z ε ρ m k 0 = 0 := by
  rw [p1tsG, map_zero, chiP_zero, zero_mul]

variable {ρ m}

/-- A function vanishing near the image of `P` under a continuous map vanishes near `P`. -/
lemma p1ts_eventually_zero {Y : Type} [TopologicalSpace Y] {f : P1tsPS → Y} {P : P1tsPS}
    (hf : ContinuousAt f P) {φ : Y → ℝ} (hφ : f P ∉ tsupport φ) (G : P1tsPS → ℝ) :
    (fun P => φ (f P) * G P) =ᶠ[𝓝 P] 0 := by
  have h := (notMem_tsupport_iff_eventuallyEq.1 hφ).comp_tendsto hf
  filter_upwards [h] with P' hP'
  change φ (f P') * G P' = 0
  rw [show φ (f P') = 0 from hP', zero_mul]

/-- **The coefficient is `C^∞`** for a smooth `ρ` supported in `p1tsLamU` and `m > 0`. -/
theorem contDiff_p1tsGt (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1tsLamU l κ₀ c) (hm : 0 < m)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1tsGt l κ₀ c z ε ρ m k) := by
  refine contDiff_iff_contDiffAt.2 fun P => ?_
  by_cases h1 : p1tsLamOf P ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ts_eventually_zero p1tsLamOf.continuous.continuousAt h1 _
  have hU := hρs h1
  have hD := contMDiffAt_p1tsData l κ₀ c z ε hU
  have hK := (contMDiffAt_p1tsKEd (q := p1tsData l κ₀ c z ε P) hU.1.1).comp P hD
  have hKc : ContinuousAt (fun P => ‖p1tsKEd (p1tsData l κ₀ c z ε P)‖ ^ 2) P :=
    (hK.continuousAt.norm).pow 2
  by_cases h2 : ‖p1tsKEd (p1tsData l κ₀ c z ε P)‖ ^ 2 ∈ tsupport p1nsRK
  swap
  · have e := p1ts_eventually_zero hKc h2 (fun P => p1nsSig m (p1tsInd c z
      (p1tsData l κ₀ c z ε P)) * crd k (p1tsXg stdCutoff c z (p1tsData l κ₀ c z ε P)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1tsGt]
    rw [show p1nsRK (‖p1tsKEd (p1tsData l κ₀ c z ε P')‖ ^ 2) * _ = 0 from hP', mul_zero]
  have hK0 : p1tsKEd (p1tsData l κ₀ c z ε P) ≠ 0 := by
    intro h0
    have := tsupport_p1nsRK h2
    rw [h0, norm_zero] at this
    norm_num at this
  have hI := (contMDiffAt_p1tsInd c z (q := p1tsData l κ₀ c z ε P) hU.1 hK0).comp P hD
  by_cases h3 : p1tsInd c z (p1tsData l κ₀ c z ε P) ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ts_eventually_zero hI.continuousAt h3
      (fun P => crd k (p1tsXg stdCutoff c z (p1tsData l κ₀ c z ε P)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1tsGt, show p1nsSig m (p1tsInd c z (p1tsData l κ₀ c z ε P')) * _ = 0 from hP',
      mul_zero, mul_zero]
  have hI0 : p1tsInd c z (p1tsData l κ₀ c z ε P) ≠ 0 :=
    (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hX := (contMDiffAt_p1tsXg isCutoff_stdCutoff c z (q := p1tsData l κ₀ c z ε P) hU.1 hK0
    hI0).comp P hD
  have hXc : ContDiffAt ℝ ∞
      (fun P => crd k (p1tsXg stdCutoff c z (p1tsData l κ₀ c z ε P))) P :=
    (LinearMap.toContinuousLinearMap (crd k)).contDiff.contDiffAt.comp P
      (contMDiffAt_iff_contDiffAt.1 hX)
  have hρP : ContDiffAt ℝ ∞ (fun P => ρ (p1tsLamOf P)) P :=
    (hρ.comp p1tsLamOf.contDiff).contDiffAt
  have hKP : ContDiffAt ℝ ∞ (fun P => p1nsRK (‖p1tsKEd (p1tsData l κ₀ c z ε P)‖ ^ 2)) P := by
    have hKd : ContDiffAt ℝ ∞ (fun P => p1tsKEd (p1tsData l κ₀ c z ε P)) P :=
      contMDiffAt_iff_contDiffAt.1 hK
    exact contDiff_p1nsRK.contDiffAt.comp P ((hKd.norm_sq ℝ))
  have hIP : ContDiffAt ℝ ∞ (fun P => p1nsSig m (p1tsInd c z (p1tsData l κ₀ c z ε P))) P :=
    (contDiff_p1nsSig m).contDiffAt.comp P (contMDiffAt_iff_contDiffAt.1 hI)
  exact hρP.mul (hKP.mul (hIP.mul hXc))

theorem contDiff_p1tsG (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1tsLamU l κ₀ c) (hm : 0 < m)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1tsG l κ₀ c z ε ρ m k) :=
  (contDiff_chiP.comp p1tsPtOf.contDiff).mul (contDiff_p1tsGt l κ₀ c z ε hρ hρs hm k)

/-- **The coefficients of the section part** as a `P1nsCoef` with `d = 10`. -/
def p1tsCoefG (As : SectionAtlas (E := E2) sphere3 ncMU) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1tsLamU l κ₀ c) (hm : 0 < m) : P1nsCoef As 10 where
  g i k := p1tsG l κ₀ c (As.center i) (As.ε i) ρ m k
  cd i k := contDiff_p1tsG l κ₀ c (As.center i) (As.ε i) hρ hρs hm k
  g0 i k := p1tsG_zero l κ₀ c (As.center i) (As.ε i) ρ m k

end Coef

end GWMemoir
