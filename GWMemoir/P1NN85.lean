import GWMemoir.P1NN84
import GWMemoir.P1NN20

/-!
# Two ghost-bubble charts of one stratum: the coefficients of the main-sphere part for a smooth
# family of domain maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), Proposition 4.12 and Theorem 5.7 (the composition
with smooth functions, pp. 107, 164–169), for the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.P1NN20` writes the new section of the transition on the main sphere,
`η'(y) = ex_y⁻¹(g(ex_{μ y} η(μ y)))`, through coefficients of the composition operator of
`GWMemoir.P1NSmTo5`, for the domain maps `μ = μ_{Q_f(κ)}`, `κ ∈ ℂ`.  The coefficients only use
the joint smoothness of `(κ, y) ↦ μ_κ y`.  Here the same for any map `N : Pa → S² → S²`, `Pa`
finite-dimensional, `C^∞` at the points of `Λ × S²` (for the transitions over `a ≠ 0`,
`N κ y = M_{p(κ)}(y)` of `GWMemoir.P1NN83`):

* `p1nf4Enc`, `P1nf4PS`, `p1nf4PtOf`, `p1nf4LamOf`, `p1nf4AOf`, `p1nf4ZOf`: the readings of a
  point of the coefficients (`ℝ² ⊕ ℝ^d ⊕ (ℝ³)³`, `d = dim Pa`, `κ` encoded in `ℝ^d`);
* `p1nf4Yp`, `p1nf4Kd`, `p1nf4Yd`, `p1nf4Ind`, `p1nf4XiM` and their smoothness at the points of
  `Λ`;
* **`contDiff_p1nf4Gc`**, **`p1nf4Coef`**: the coefficients as a `P1nsCoef` (`ρ` supported in
  `p1nf4LamU Λ`);
* **`p1nf4_SB_isRep`**: on inputs representing `A`, `ι Z`, with `ρ = 1` at `κ`, `|K| = 1` and the
  margin `1 + ⟪c(y), Y⟫ ≥ 2m`, the output blocks represent `y ↦ ex_y⁻¹(g(N K(N_κ y, A, Z)))`;
* **`p1nf4KE_act`**, **`norm_p1nf4KE_act`**, `p1nf4_out_act`: at the moved sections `A`, `Z` of
  `GWMemoir.P1NN83`/`P1NN84`, `K = ι ex_{M y} η(M y)` where the height of `M y` is `≤ h₁`, and
  `|K| = 1` everywhere;
* `p1nf4_coef_witness`: the hypotheses on `ρ` and `N` hold for `ρ = 0` and the identity family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

/-! ## 1. Readings -/

section Read

variable (Pa) in
lemma p1nf4_finrank : Module.finrank ℝ Pa = Module.finrank ℝ (Fin (Module.finrank ℝ Pa) → ℝ) := by
  rw [Module.finrank_fin_fun]

/-- **A linear identification of `Pa` with `ℝ^d`**, `d = dim Pa`. -/
def p1nf4Enc : Pa ≃L[ℝ] (Fin (Module.finrank ℝ Pa) → ℝ) :=
  (LinearEquiv.ofFinrankEq _ _ (p1nf4_finrank Pa)).toContinuousLinearEquiv

variable (Pa) in
/-- The space of the points of the coefficients with `d = dim Pa` parameters. -/
abbrev P1nf4PS := Fin 2 ⊕ P1nsIx (Module.finrank ℝ Pa) → ℝ

/-- The strip point `p`. -/
def p1nf4PtOf : P1nf4PS Pa →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj (Sum.inl 0)).prod (ContinuousLinearMap.proj (Sum.inl 1))

/-- The parameters `λ ∈ ℝ^d`. -/
def p1nf4LamOf : P1nf4PS Pa →L[ℝ] (Fin (Module.finrank ℝ Pa) → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inr (Sum.inl j))

/-- The first section, read in `ℝ³`. -/
def p1nf4AOf : P1nf4PS Pa →L[ℝ] E3 :=
  ∑ l : Fin (Module.finrank ℝ E3),
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ⊕ P1nsIx (Module.finrank ℝ Pa) => ℝ)
      (Sum.inr (Sum.inr (0, l)))).smulRight (Module.finBasis ℝ E3 l)

/-- The second section, read in `ℝ²` through the first two coordinates of `ℝ³`. -/
def p1nf4ZOf : P1nf4PS Pa →L[ℝ] E2 :=
  ∑ l : Fin (Module.finrank ℝ E2),
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ⊕ P1nsIx (Module.finrank ℝ Pa) => ℝ)
      (Sum.inr (Sum.inr (1, Fin.castLE p1ns_finrank_le l)))).smulRight (Module.finBasis ℝ E2 l)

lemma p1nf4AOf_eq (P : P1nf4PS Pa) {A : E3}
    (h : ∀ l, P (Sum.inr (Sum.inr (0, l))) = crd l A) : p1nf4AOf P = A := by
  simp only [p1nf4AOf, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, h]
  exact (Module.finBasis ℝ E3).sum_repr A

lemma p1nf4ZOf_eq (P : P1nf4PS Pa) {Z : E2}
    (h : ∀ l, P (Sum.inr (Sum.inr (1, l))) = crd l (p1nsI23 Z)) : p1nf4ZOf P = Z := by
  simp only [p1nf4ZOf, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, h]
  have e : ∀ l : Fin (Module.finrank ℝ E2),
      crd (Fin.castLE p1ns_finrank_le l : Fin (Module.finrank ℝ E3)) (p1nsI23 Z) = crd l Z :=
    fun l => crd_p1nsI23_castLE l Z
  simp only [e]
  exact (Module.finBasis ℝ E2).sum_repr Z

end Read

/-! ## 2. The pointwise map at a point `(κ, x, A, Z)` -/


section Point

variable (N : Pa → S2 → S2) (gf : S2 → S2) (z : S2)

/-- The moved point `N_κ(ψ_z⁻¹ x)`. -/
def p1nf4Yp (d : Pa × E2 × E3 × E2) : S2 :=
  N d.1 ((extChartAt 𝓘(ℝ, E2) z).symm d.2.1)

/-- The point `K` at `(κ, x, A, Z)`. -/
def p1nf4Kd (d : Pa × E2 × E3 × E2) : E3 := p1nnKE (p1nf4Yp N z d) d.2.2.1 d.2.2.2

/-- The target point `Y = g(N K)` in `ℝ³`. -/
def p1nf4Yd (d : Pa × E2 × E3 × E2) : E3 := ((gf (retr (p1nf4Kd N z d)) : S2) : E3)

/-- The quantity `1 + ⟪c(y), Y⟫`, `y = ψ_z⁻¹ x`. -/
def p1nf4Ind (d : Pa × E2 × E3 × E2) : ℝ := 1 + inner ℝ (mmCn z d.2.1) (p1nf4Yd N gf z d)

/-- The reading of the new section at `(κ, x, A, Z)`. -/
def p1nf4XiM (d : Pa × E2 × E3 × E2) : E2 := p1nnRdM z d.2.1 (p1nf4Yd N gf z d)

variable {N} {Λ : Set Pa}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => N q.1 q.2) (κ, y)) {gf}
  (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf)

variable (Pa) in
/-- The model of the space `Pa × ℝ² × ℝ³ × ℝ²` of the points `(κ, x, A, Z)`. -/
abbrev p1nf4IM : ModelWithCorners ℝ (Pa × E2 × E3 × E2)
    (ModelProd Pa (ModelProd E2 (ModelProd E3 E2))) :=
  𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))

include hNf in
/-- The moved point is `C^∞` at the points of `Λ`. -/
theorem contMDiffAt_p1nf4Yp {d : Pa × E2 × E3 × E2} (hd : d.1 ∈ Λ) :
    ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ (p1nf4Yp N z) d := by
  have hx : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ (fun d : Pa × E2 × E3 × E2 => d.2.1) d :=
    contMDiffAt_fst.comp d contMDiffAt_snd
  have hpair : ContMDiffAt (p1nf4IM Pa) (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) ∞
      (fun d : Pa × E2 × E3 × E2 => (d.1, (extChartAt 𝓘(ℝ, E2) z).symm d.2.1)) d :=
    contMDiffAt_fst.prodMk ((contMDiff_s2_symm z).contMDiffAt.comp d hx)
  have h : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞
      ((fun q : Pa × S2 => N q.1 q.2) ∘
        (fun d : Pa × E2 × E3 × E2 => (d.1, (extChartAt 𝓘(ℝ, E2) z).symm d.2.1))) d :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) d (hNf d.1 hd _) hpair
  exact h

include hNf in
/-- `K` is `C^∞` in `(κ, x, A, Z)` at the points of `Λ`. -/
theorem contMDiffAt_p1nf4Kd {d : Pa × E2 × E3 × E2} (hd : d.1 ∈ Λ) :
    ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E3) ∞ (p1nf4Kd N z) d := by
  have hA : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E3) ∞ (fun d : Pa × E2 × E3 × E2 => d.2.2.1) d :=
    contMDiffAt_fst.comp d (contMDiffAt_snd.comp d contMDiffAt_snd)
  have hZ : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ (fun d : Pa × E2 × E3 × E2 => d.2.2.2) d :=
    contMDiffAt_snd.comp d (contMDiffAt_snd.comp d contMDiffAt_snd)
  have hin : ContMDiffAt (p1nf4IM Pa) (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))) ∞
      (fun d : Pa × E2 × E3 × E2 => (p1nf4Yp N z d, d.2.2.1, d.2.2.2)) d :=
    (contMDiffAt_p1nf4Yp z hNf hd).prodMk (hA.prodMk hZ)
  have h : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E3) ∞
      ((fun q : S2 × E3 × E2 => p1nnKE q.1 q.2.1 q.2.2) ∘
        (fun d : Pa × E2 × E3 × E2 => (p1nf4Yp N z d, d.2.2.1, d.2.2.2))) d :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))) d
      (contMDiffAt_p1nnKE _ _ _) hin
  exact h

include hNf hg in
/-- `Y` is `C^∞` at the points of `Λ` and `K ≠ 0`. -/
theorem contMDiffAt_p1nf4Yd {d : Pa × E2 × E3 × E2} (hd : d.1 ∈ Λ)
    (hK : p1nf4Kd N z d ≠ 0) :
    ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E3) ∞ (p1nf4Yd N gf z) d := by
  have hr := ContMDiffAt.comp d (ncM_contMDiffAt_retr hK) (contMDiffAt_p1nf4Kd z hNf hd)
  have hgr := ContMDiffAt.comp d hg.contMDiffAt hr
  exact (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp d hgr

include hNf hg in
/-- **The reading is `C^∞`** at the points of `Λ`, `K ≠ 0` and `1 + ⟪c(y), Y⟫ ≠ 0`. -/
theorem contMDiffAt_p1nf4XiM {d : Pa × E2 × E3 × E2} (hd : d.1 ∈ Λ)
    (hK : p1nf4Kd N z d ≠ 0) (hI : p1nf4Ind N gf z d ≠ 0) :
    ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ (p1nf4XiM N gf z) d := by
  have hx : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ (fun d : Pa × E2 × E3 × E2 => d.2.1) d :=
    contMDiffAt_fst.comp d contMDiffAt_snd
  have hw : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2 × E3) ∞
      (fun d : Pa × E2 × E3 × E2 => (d.2.1, p1nf4Yd N gf z d)) d :=
    hx.prodMk_space (contMDiffAt_p1nf4Yd z hNf hg hd hK)
  have h : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ ((fun w : E2 × E3 => p1nnRdM z w.1 w.2) ∘
      (fun d : Pa × E2 × E3 × E2 => (d.2.1, p1nf4Yd N gf z d))) d :=
    ContMDiffAt.comp d (contDiffAt_p1nnRdM z hI).contMDiffAt hw
  exact h

include hNf hg in
lemma contMDiffAt_p1nf4Ind {d : Pa × E2 × E3 × E2} (hd : d.1 ∈ Λ)
    (hK : p1nf4Kd N z d ≠ 0) : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ) ∞ (p1nf4Ind N gf z) d := by
  have hx : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ (fun d : Pa × E2 × E3 × E2 => d.2.1) d :=
    contMDiffAt_fst.comp d contMDiffAt_snd
  have hCn : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E3) ∞ (fun d : Pa × E2 × E3 × E2 => mmCn z d.2.1) d :=
    ContMDiffAt.comp (g := mmCn z) (f := fun d : Pa × E2 × E3 × E2 => d.2.1) d
      (contDiffAt_mmCn z d.2.1).contMDiffAt hx
  have hpr : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E3 × E3) ∞
      (fun d : Pa × E2 × E3 × E2 => (mmCn z d.2.1, p1nf4Yd N gf z d)) d :=
    hCn.prodMk_space (contMDiffAt_p1nf4Yd z hNf hg hd hK)
  have hinner : ContDiff ℝ ∞ fun w : E3 × E3 => 1 + inner ℝ w.1 w.2 :=
    contDiff_const.add (contDiff_fst.inner ℝ contDiff_snd)
  have h : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ) ∞ ((fun w : E3 × E3 => 1 + inner ℝ w.1 w.2) ∘
      (fun d : Pa × E2 × E3 × E2 => (mmCn z d.2.1, p1nf4Yd N gf z d))) d :=
    hinner.contMDiff.contMDiffAt.comp d hpr
  exact h

end Point

/-! ## 3. The coefficients -/

section Coef

variable (N : Pa → S2 → S2) (gf : S2 → S2) (z : S2) (ε : ℝ)
  (ρ : (Fin (Module.finrank ℝ Pa) → ℝ) → ℝ) (m : ℝ) {Λ : Set Pa}

/-- The point `(κ, x, A, Z)` read from a point of the coefficients in the disc of centre `z` and
scale `ε`. -/
def p1nf4Data (P : (P1nf4PS Pa)) : Pa × E2 × E3 × E2 :=
  (p1nf4Enc.symm (p1nf4LamOf P), p1nsPl z ε (p1nf4PtOf P), p1nf4AOf P, p1nf4ZOf P)

lemma contMDiffAt_p1nf4Data (P : (P1nf4PS Pa)) :
    ContMDiffAt 𝓘(ℝ, (P1nf4PS Pa)) (p1nf4IM Pa) ∞ (p1nf4Data z ε) P := by
  have ha : ContMDiffAt 𝓘(ℝ, (P1nf4PS Pa)) 𝓘(ℝ, Pa) ∞
      (fun P : (P1nf4PS Pa) => p1nf4Enc.symm (p1nf4LamOf P)) P :=
    (p1nf4Enc.symm.contDiff.comp p1nf4LamOf.contDiff).contMDiff.contMDiffAt
  have hx : ContMDiffAt 𝓘(ℝ, (P1nf4PS Pa)) 𝓘(ℝ, E2) ∞
      (fun P : (P1nf4PS Pa) => p1nsPl z ε (p1nf4PtOf P)) P :=
    ((contDiff_p1nsPl z ε).comp p1nf4PtOf.contDiff).contMDiff.contMDiffAt
  have hA : ContMDiffAt 𝓘(ℝ, (P1nf4PS Pa)) 𝓘(ℝ, E3) ∞ (fun P : (P1nf4PS Pa) => p1nf4AOf P) P :=
    p1nf4AOf.contDiff.contMDiff.contMDiffAt
  have hZ : ContMDiffAt 𝓘(ℝ, (P1nf4PS Pa)) 𝓘(ℝ, E2) ∞ (fun P : (P1nf4PS Pa) => p1nf4ZOf P) P :=
    p1nf4ZOf.contDiff.contMDiff.contMDiffAt
  exact ha.prodMk (hx.prodMk (hA.prodMk hZ))

/-- The factor of the coefficient after `χ(p)`. -/
def p1nf4Gct (k : Fin (Module.finrank ℝ E2)) (P : (P1nf4PS Pa)) : ℝ :=
  ρ (p1nf4LamOf P) * (p1nsRK (‖p1nf4Kd N z (p1nf4Data z ε P)‖ ^ 2) *
    (p1nsSig m (p1nf4Ind N gf z (p1nf4Data z ε P)) * crd k (p1nf4XiM N gf z (p1nf4Data z ε P))))

/-- **The coefficient** in the disc of centre `z` and scale `ε`. -/
def p1nf4Gc (k : Fin (Module.finrank ℝ E2)) (P : (P1nf4PS Pa)) : ℝ :=
  chiP (p1nf4PtOf P) * p1nf4Gct N gf z ε ρ m k P

lemma p1nf4Gc_zero (k : Fin (Module.finrank ℝ E2)) : p1nf4Gc N gf z ε ρ m k 0 = 0 := by
  rw [p1nf4Gc, map_zero, chiP_zero, zero_mul]

/-- The parameters `λ ∈ ℝ^d` whose point `ι⁻¹ λ ∈ Pa` lies in `Λ`. -/
def p1nf4LamU (Λ : Set Pa) : Set (Fin (Module.finrank ℝ Pa) → ℝ) := {l | p1nf4Enc.symm l ∈ Λ}

lemma isOpen_p1nf4LamU {Λ : Set Pa} (hΛ : IsOpen Λ) : IsOpen (p1nf4LamU Λ) :=
  hΛ.preimage p1nf4Enc.symm.continuous

variable {N gf ρ m}

/-- **The coefficient is `C^∞`** for a smooth `ρ` supported in `p1nf4LamU` and `m > 0`. -/
theorem contDiff_p1nf4Gct
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => N q.1 q.2) (κ, y))
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nf4LamU Λ) (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1nf4Gct N gf z ε ρ m k) := by
  refine contDiff_iff_contDiffAt.2 fun P => ?_
  by_cases h1 : p1nf4LamOf P ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1nn_eventually_zero p1nf4LamOf.continuous.continuousAt h1 _
  have hU : (p1nf4Data z ε P).1 ∈ Λ := hρs h1
  have hD := contMDiffAt_p1nf4Data z ε P
  have hK : ContDiffAt ℝ ∞ (fun P => p1nf4Kd N z (p1nf4Data z ε P)) P :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_p1nf4Kd z hNf hU).comp P hD)
  have hKc : ContinuousAt (fun P => ‖p1nf4Kd N z (p1nf4Data z ε P)‖ ^ 2) P :=
    (hK.continuousAt.norm).pow 2
  by_cases h2 : ‖p1nf4Kd N z (p1nf4Data z ε P)‖ ^ 2 ∈ tsupport p1nsRK
  swap
  · have e := p1nn_eventually_zero hKc h2 (fun P => p1nsSig m (p1nf4Ind N gf z
      (p1nf4Data z ε P)) * crd k (p1nf4XiM N gf z (p1nf4Data z ε P)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1nf4Gct]
    rw [show p1nsRK (‖p1nf4Kd N z (p1nf4Data z ε P')‖ ^ 2) * _ = 0 from hP', mul_zero]
  have hK0 : p1nf4Kd N z (p1nf4Data z ε P) ≠ 0 := by
    intro h0
    have := tsupport_p1nsRK h2
    rw [h0, norm_zero] at this
    norm_num at this
  have hI : ContDiffAt ℝ ∞ (fun P => p1nf4Ind N gf z (p1nf4Data z ε P)) P :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_p1nf4Ind z hNf hg hU hK0).comp P hD)
  by_cases h3 : p1nf4Ind N gf z (p1nf4Data z ε P) ∈ tsupport (p1nsSig m)
  swap
  · have e := p1nn_eventually_zero hI.continuousAt h3
      (fun P => crd k (p1nf4XiM N gf z (p1nf4Data z ε P)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1nf4Gct, show p1nsSig m (p1nf4Ind N gf z (p1nf4Data z ε P')) * _ = 0 from hP',
      mul_zero, mul_zero]
  have hI0 : p1nf4Ind N gf z (p1nf4Data z ε P) ≠ 0 :=
    (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hX : ContDiffAt ℝ ∞ (fun P => p1nf4XiM N gf z (p1nf4Data z ε P)) P :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_p1nf4XiM z hNf hg hU hK0 hI0).comp P hD)
  have hXc : ContDiffAt ℝ ∞ (fun P => crd k (p1nf4XiM N gf z (p1nf4Data z ε P))) P :=
    (LinearMap.toContinuousLinearMap (crd k)).contDiff.contDiffAt.comp P hX
  have hρP : ContDiffAt ℝ ∞ (fun P => ρ (p1nf4LamOf P)) P :=
    (hρ.comp p1nf4LamOf.contDiff).contDiffAt
  have hKP : ContDiffAt ℝ ∞ (fun P => p1nsRK (‖p1nf4Kd N z (p1nf4Data z ε P)‖ ^ 2)) P :=
    contDiff_p1nsRK.contDiffAt.comp P (hK.norm_sq ℝ)
  have hIP : ContDiffAt ℝ ∞ (fun P => p1nsSig m (p1nf4Ind N gf z (p1nf4Data z ε P))) P :=
    (contDiff_p1nsSig m).contDiffAt.comp P hI
  exact hρP.mul (hKP.mul (hIP.mul hXc))

theorem contDiff_p1nf4Gc
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => N q.1 q.2) (κ, y))
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nf4LamU Λ) (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1nf4Gc N gf z ε ρ m k) :=
  (contDiff_chiP.comp p1nf4PtOf.contDiff).mul (contDiff_p1nf4Gct z ε hNf hg hρ hρs hm k)

/-- **The coefficients of the main-sphere part** as a `P1nsCoef`. -/
def p1nf4Coef (As : SectionAtlas (E := E2) sphere3 ncMU)
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => N q.1 q.2) (κ, y))
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nf4LamU Λ) (hm : 0 < m) : P1nsCoef As (Module.finrank ℝ Pa) where
  g i k := p1nf4Gc N gf (As.center i) (As.ε i) ρ m k
  cd i k := contDiff_p1nf4Gc (As.center i) (As.ε i) hNf hg hρ hρs hm k
  g0 i k := p1nf4Gc_zero N gf (As.center i) (As.ε i) ρ m k

end Coef

/-! ## 4. The output blocks -/

section Rep

variable {N : Pa → S2 → S2} {Λ : Set Pa} {gf : S2 → S2} {As : SectionAtlas (E := E2) sphere3 ncMU}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

/-- **The output blocks represent `ex⁻¹(g(N K))`**: for inputs `X = (κ, v₁, v₂, ·)` with
`v₁ ~ A`, `v₂ ~ ι Z`, `ρ(κ) = 1`, `|K(N_κ y, A(y), Z(y))| = 1` and `1 + ⟪c(y), Y(y)⟫ ≥ 2m` for
all `y`, the output blocks represent `y ↦ ex_y⁻¹(g(N K(N_κ y, A(y), Z(y))))`. -/
theorem p1nf4_SB_isRep (GB : GlueData (p1nsCst E3 As))
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => N q.1 q.2) (κ, y))
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) {ρ : (Fin (Module.finrank ℝ Pa) → ℝ) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nf4LamU Λ) {m : ℝ} (hm : 0 < m) {κ : Pa} {Af : S2 → E3}
    {Zf : S2 → E2} {X : (p1nsX (Module.finrank ℝ Pa) As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin (Module.finrank ℝ Pa) → ℝ) = p1nf4Enc κ)
    (hX1 : IsRep (A := p1nsCst E3 As) Af X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Zf y)) X.2.2.1)
    (hρ1 : ρ (p1nf4Enc κ) = 1)
    (hK : ∀ y, ‖p1nnKE (N κ y) (Af y) (Zf y)‖ = 1)
    (hmar : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((gf (retr (p1nnKE (N κ y) (Af y) (Zf y))) : S2) : E3)) :
    IsRep (fun y : sphere3.S =>
        p1NLocInv y (gf (retr (p1nnKE (N κ y) (Af y) (Zf y)))))
      (p1nsSB GB δs h0s hmonos (p1nf4Coef As hNf hg hρ hρs hm) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1nf4Coef As hNf hg hρ hρs hm) 0 X (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX1 i l,
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX2 i l] with p hp h1p h2p
  change (H.val ((p1nsSB GB δs h0s hmonos _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp]
  set z := As.center i
  set ε := As.ε i
  set y := sphere3.discPt z ε p with hydef
  set Kf := fun y : S2 => p1nnKE (N κ y) (Af y) (Zf y) with hKf
  change discCut p * p1nf4Gc N gf z ε ρ m k _ =
    discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) y z y (p1NLocInv y (gf (retr (Kf y)))))
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin (Module.finrank ℝ Pa) → ℝ) (p1nsV X) i p with hPdef
  have hlam : p1nf4LamOf P = p1nf4Enc κ := by
    funext j
    change (X.1 : Fin (Module.finrank ℝ Pa) → ℝ) j * chiP p = _
    rw [hchi, mul_one, hXl]
  have hpt : p1nf4PtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hAv : p1nf4AOf P = Af y := by
    refine p1nf4AOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h1p l, hchi, one_mul]
  have hZv : p1nf4ZOf P = Zf y := by
    refine p1nf4ZOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h2p l, hchi, one_mul]
  have hdata : p1nf4Data z ε P = (κ, p1nsPl z ε p, Af y, Zf y) := by
    unfold p1nf4Data
    rw [hlam, hpt, hAv, hZv, ContinuousLinearEquiv.symm_apply_apply]
  have hKd : p1nf4Kd N z (p1nf4Data z ε P) = Kf y := by
    rw [hdata]; rfl
  have hKn : ‖p1nf4Kd N z (p1nf4Data z ε P)‖ ^ 2 = 1 := by
    rw [hKd, hK y, one_pow]
  have hInd : 2 * m ≤ p1nf4Ind N gf z (p1nf4Data z ε P) := by
    unfold p1nf4Ind p1nf4Yd
    rw [hKd, hdata]
    exact hmar y
  have hval : crd k (p1nf4XiM N gf z (p1nf4Data z ε P)) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) y z y (p1NLocInv y (gf (retr (Kf y))))) := by
    unfold p1nf4XiM p1nf4Yd
    rw [hKd, hdata]
    exact congrArg (crd k) (p1nnRdM_eq z (p1nsPl z ε p) (gf (retr (Kf y))))
  unfold p1nf4Gc p1nf4Gct
  rw [hpt, hchi, hlam, hρ1, hKn, p1nsRK_one (by norm_num), p1nsSig_one hm hInd, hval]
  ring

end Rep

/-! ## 5. At the moved sections -/

section Act

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {cf : Pa → p1Conf3}

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **At the moved sections**: where the height of `M y` is `≤ h₁`, `M = M_{p(κ)}`,
`K(M y, A(y), Z(y)) = ι ex_{M y} η(M y)`. -/
theorem p1nf4KE_act (q : ((ScBanach.const Pa).prod EU) 0) {y : S2}
    (hy : p1nsHt (p1nf4Mu cf q.1 y) ≤ p1nnH1) :
    p1nnKE (p1nf4Mu cf q.1 y) (p1nf4Aq hA δ h0 hmono hD cf q y)
        (p1nf4Zq hA δ h0 hmono hD cf p1nnPhiB q y) =
      ((p1NLoc.ex ⟨p1nf4Mu cf q.1 y,
        p1NEta hA δ h0 hmono hD q.2 (Sum.inl (p1nf4Mu cf q.1 y))⟩ : S2) : E3) := by
  set y' := p1nf4Mu cf q.1 y with hy'
  set η := p1NEta hA δ h0 hmono hD q.2 with hη
  set G : E3 := ((p1NLoc.ex ⟨y', η (Sum.inl y')⟩ : S2) : E3) with hG
  have h1 : p1nsHt y' ≤ 4 / 5 → p1lG (p1lCen (y' : E3)) y' (p1nf4Aq hA δ h0 hmono hD cf q y) =
      G := fun h => by
    change p1lG (p1lCen (y' : E3)) y' (p1nsAf η y') = G
    rw [p1nsAf_far η h, hG, p1NLoc_ex_coe]
  have h2 : 1 / 2 ≤ p1nsHt y' →
      ((p1nnNk y' (p1nf4Zq hA δ h0 hmono hD cf p1nnPhiB q y) : S2) : E3) = G := fun h => by
    have hZ := p1nf4Zq_far hA δ h0 hmono hD p1nnPhiB q (p1nnPhiB_eq_one hy) (by linarith)
    rw [hG, hZ]
    have hs : y' ∈ (φ₂).source := p1ns_mem_source (p1ns_ne_neg_of_ht (by linarith))
    rw [p1NLoc_chart hs (p1ns_cen_eq h)]
    rfl
  unfold p1nnKE
  by_cases hlo : p1nsHt y' ≤ 4 / 5
  · by_cases hhi : 1 / 2 ≤ p1nsHt y'
    · rw [h1 hlo, h2 hhi, ← add_smul, sub_add_cancel, one_smul]
    · rw [p1nsTht, p1nsCut_eq_zero (by norm_num) (not_le.1 hhi).le, h1 hlo]; simp
  · rw [p1nsTht, p1nsCut_eq_one (by norm_num) (not_le.1 hlo).le,
      h2 (by linarith [not_le.1 hlo])]
    simp

/-- **`|K| = 1` at the moved sections**, for every `y`. -/
theorem norm_p1nf4KE_act (q : ((ScBanach.const Pa).prod EU) 0) (y : S2) :
    ‖p1nnKE (p1nf4Mu cf q.1 y) (p1nf4Aq hA δ h0 hmono hD cf q y)
        (p1nf4Zq hA δ h0 hmono hD cf p1nnPhiB q y)‖ = 1 := by
  by_cases hy : p1nsHt (p1nf4Mu cf q.1 y) ≤ p1nnH1
  · rw [p1nf4KE_act hA δ h0 hmono hD q hy]
    exact norm_eq_of_mem_sphere _
  · have hθ : p1nsTht (p1nf4Mu cf q.1 y) = 1 :=
      p1nsCut_eq_one (by norm_num) (by linarith [not_le.1 hy, p1nn_four_fifths_lt_h1])
    rw [p1nnKE, hθ, sub_self, zero_smul, zero_add, one_smul]
    exact norm_eq_of_mem_sphere _

/-- **The section given by the output at the moved sections**: where the height of `M y` is
`≤ h₁`, `ex_y⁻¹(g(N K)) = ex_y⁻¹(g(ex_{M y} η(M y)))`. -/
theorem p1nf4_out_act (gf : S2 → S2) (q : ((ScBanach.const Pa).prod EU) 0) {y : S2}
    (hy : p1nsHt (p1nf4Mu cf q.1 y) ≤ p1nnH1) :
    p1NLocInv y (gf (retr (p1nnKE (p1nf4Mu cf q.1 y) (p1nf4Aq hA δ h0 hmono hD cf q y)
        (p1nf4Zq hA δ h0 hmono hD cf p1nnPhiB q y)))) =
      p1NLocInv y (gf (p1NLoc.ex ⟨p1nf4Mu cf q.1 y,
        p1NEta hA δ h0 hmono hD q.2 (Sum.inl (p1nf4Mu cf q.1 y))⟩)) := by
  rw [p1nf4KE_act hA δ h0 hmono hD q hy, retr_coe]

end Act

/-! ## 6. Witness -/

/-- **Witness**: `ρ = 0` is smooth and supported in `p1nf4LamU Λ` for every `Λ`, the family
`N κ y = M_{p(κ)}(y)` of a family of triples smooth on `Λ` is jointly smooth there
(`contMDiffAt_p1nf4Mu`; e.g. the constant triple `p1Std`), and `g = id` is smooth. -/
theorem p1nf4_coef_witness (Λ : Set (ℂ × E2)) :
    ContDiff ℝ ∞ (0 : (Fin (Module.finrank ℝ (ℂ × E2)) → ℝ) → ℝ) ∧
      tsupport (0 : (Fin (Module.finrank ℝ (ℂ × E2)) → ℝ) → ℝ) ⊆ p1nf4LamU Λ ∧
      (∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ × E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun q : (ℂ × E2) × S2 => p1Mob ((fun _ : ℂ × E2 => p1Std) q.1) q.2) (κ, y)) ∧
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (id : S2 → S2) := by
  refine ⟨contDiff_const, ?_, fun κ hκ y => contMDiffAt_p1nf4Mu
    (Λ := Λ) (fun _ _ => contMDiffAt_const) hκ y, contMDiff_id⟩
  rw [tsupport, Function.support_zero, closure_empty]
  exact empty_subset _

end GWMemoir
