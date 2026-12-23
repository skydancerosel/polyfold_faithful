import GWMemoir.P1NN85
import GWMemoir.P1NN29

/-!
# The composition with a target map depending on the parameter and on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 and Thm 5.7 (the
composition with smooth functions), for the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`
at the centres `y ↦ M_{c(y)}(u₀(y))` (Lemmas 3.14–3.17).

`GWMemoir.P1NN85` and `P1NN29` represent `y ↦ ex_y⁻¹(g(N K))` and `y ↦ G(ξ(y))` for one map `g`,
`G`.  Here `g = g_{κ,y}` and `G = G_{κ,y}` depend smoothly on the parameter `κ` and on the
point `y`.

* `p1heCoef`, **`p1he_SB_isRep`**: the main sphere;
* `p1heGhCoef`, **`p1he_ghSB_isRep`**: the spheres of degree `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

section Point

variable (N : Pa → S2 → S2) (gf : Pa → S2 → S2 → S2) (z : S2)

/-- The target point `Y = g(N K)` in `ℝ³`. -/
def p1heYd (d : Pa × E2 × E3 × E2) : E3 :=
  ((gf d.1 ((extChartAt 𝓘(ℝ, E2) z).symm d.2.1) (retr (p1nf4Kd N z d)) : S2) : E3)

/-- The quantity `1 + ⟪c(y), Y⟫`, `y = ψ_z⁻¹ x`. -/
def p1heInd (d : Pa × E2 × E3 × E2) : ℝ := 1 + inner ℝ (mmCn z d.2.1) (p1heYd N gf z d)

/-- The reading of the new section at `(κ, x, A, Z)`. -/
def p1heXiM (d : Pa × E2 × E3 × E2) : E2 := p1nnRdM z d.2.1 (p1heYd N gf z d)

variable {N} {Λ : Set Pa}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => N q.1 q.2) (κ, y)) {gf}
  (hg : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => gf q.1 q.2.1 q.2.2) (κ, y, w))

include hNf hg in
/-- `Y` is `C^∞` at the points of `Λ` and `K ≠ 0`. -/
theorem contMDiffAt_p1heYd {d : Pa × E2 × E3 × E2} (hd : d.1 ∈ Λ)
    (hK : p1nf4Kd N z d ≠ 0) :
    ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E3) ∞ (p1heYd N gf z) d := by
  have hr := ContMDiffAt.comp d (ncM_contMDiffAt_retr hK) (contMDiffAt_p1nf4Kd z hNf hd)
  have hx : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ (fun d : Pa × E2 × E3 × E2 => d.2.1) d :=
    contMDiffAt_fst.comp d contMDiffAt_snd
  have hin : ContMDiffAt (p1nf4IM Pa) (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) ∞
      (fun d : Pa × E2 × E3 × E2 => (d.1, (extChartAt 𝓘(ℝ, E2) z).symm d.2.1,
        retr (p1nf4Kd N z d))) d :=
    contMDiffAt_fst.prodMk (((contMDiff_s2_symm z).contMDiffAt.comp d hx).prodMk hr)
  have hgr : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞
      ((fun q : Pa × S2 × S2 => gf q.1 q.2.1 q.2.2) ∘ fun d : Pa × E2 × E3 × E2 =>
        (d.1, (extChartAt 𝓘(ℝ, E2) z).symm d.2.1, retr (p1nf4Kd N z d))) d :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) d (hg d.1 hd _ _) hin
  exact (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp d hgr

include hNf hg in
/-- **The reading is `C^∞`** at the points of `Λ`, `K ≠ 0` and `1 + ⟪c(y), Y⟫ ≠ 0`. -/
theorem contMDiffAt_p1heXiM {d : Pa × E2 × E3 × E2} (hd : d.1 ∈ Λ)
    (hK : p1nf4Kd N z d ≠ 0) (hI : p1heInd N gf z d ≠ 0) :
    ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ (p1heXiM N gf z) d := by
  have hx : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ (fun d : Pa × E2 × E3 × E2 => d.2.1) d :=
    contMDiffAt_fst.comp d contMDiffAt_snd
  have hw : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2 × E3) ∞
      (fun d : Pa × E2 × E3 × E2 => (d.2.1, p1heYd N gf z d)) d :=
    hx.prodMk_space (contMDiffAt_p1heYd z hNf hg hd hK)
  have h : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ ((fun w : E2 × E3 => p1nnRdM z w.1 w.2) ∘
      (fun d : Pa × E2 × E3 × E2 => (d.2.1, p1heYd N gf z d))) d :=
    ContMDiffAt.comp d (contDiffAt_p1nnRdM z hI).contMDiffAt hw
  exact h

include hNf hg in
lemma contMDiffAt_p1heInd {d : Pa × E2 × E3 × E2} (hd : d.1 ∈ Λ)
    (hK : p1nf4Kd N z d ≠ 0) : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ) ∞ (p1heInd N gf z) d := by
  have hx : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ (fun d : Pa × E2 × E3 × E2 => d.2.1) d :=
    contMDiffAt_fst.comp d contMDiffAt_snd
  have hCn : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E3) ∞ (fun d : Pa × E2 × E3 × E2 => mmCn z d.2.1) d :=
    ContMDiffAt.comp (g := mmCn z) (f := fun d : Pa × E2 × E3 × E2 => d.2.1) d
      (contDiffAt_mmCn z d.2.1).contMDiffAt hx
  have hpr : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E3 × E3) ∞
      (fun d : Pa × E2 × E3 × E2 => (mmCn z d.2.1, p1heYd N gf z d)) d :=
    hCn.prodMk_space (contMDiffAt_p1heYd z hNf hg hd hK)
  have hinner : ContDiff ℝ ∞ fun w : E3 × E3 => 1 + inner ℝ w.1 w.2 :=
    contDiff_const.add (contDiff_fst.inner ℝ contDiff_snd)
  have h : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ) ∞ ((fun w : E3 × E3 => 1 + inner ℝ w.1 w.2) ∘
      (fun d : Pa × E2 × E3 × E2 => (mmCn z d.2.1, p1heYd N gf z d))) d :=
    hinner.contMDiff.contMDiffAt.comp d hpr
  exact h

end Point

/-! ## 3. The coefficients -/

section Coef

variable (N : Pa → S2 → S2) (gf : Pa → S2 → S2 → S2) (z : S2) (ε : ℝ)
  (ρ : (Fin (Module.finrank ℝ Pa) → ℝ) → ℝ) (m : ℝ) {Λ : Set Pa}

/-- The factor of the coefficient after `χ(p)`. -/
def p1heGct (k : Fin (Module.finrank ℝ E2)) (P : (P1nf4PS Pa)) : ℝ :=
  ρ (p1nf4LamOf P) * (p1nsRK (‖p1nf4Kd N z (p1nf4Data z ε P)‖ ^ 2) *
    (p1nsSig m (p1heInd N gf z (p1nf4Data z ε P)) * crd k (p1heXiM N gf z (p1nf4Data z ε P))))

/-- **The coefficient** in the disc of centre `z` and scale `ε`. -/
def p1heGc (k : Fin (Module.finrank ℝ E2)) (P : (P1nf4PS Pa)) : ℝ :=
  chiP (p1nf4PtOf P) * p1heGct N gf z ε ρ m k P

lemma p1heGc_zero (k : Fin (Module.finrank ℝ E2)) : p1heGc N gf z ε ρ m k 0 = 0 := by
  rw [p1heGc, map_zero, chiP_zero, zero_mul]

variable {N gf ρ m}

/-- **The coefficient is `C^∞`** for a smooth `ρ` supported in `p1nf4LamU` and `m > 0`. -/
theorem contDiff_p1heGct
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => N q.1 q.2) (κ, y))
    (hg : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => gf q.1 q.2.1 q.2.2) (κ, y, w)) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nf4LamU Λ) (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1heGct N gf z ε ρ m k) := by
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
  · have e := p1nn_eventually_zero hKc h2 (fun P => p1nsSig m (p1heInd N gf z
      (p1nf4Data z ε P)) * crd k (p1heXiM N gf z (p1nf4Data z ε P)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1heGct]
    rw [show p1nsRK (‖p1nf4Kd N z (p1nf4Data z ε P')‖ ^ 2) * _ = 0 from hP', mul_zero]
  have hK0 : p1nf4Kd N z (p1nf4Data z ε P) ≠ 0 := by
    intro h0
    have := tsupport_p1nsRK h2
    rw [h0, norm_zero] at this
    norm_num at this
  have hI : ContDiffAt ℝ ∞ (fun P => p1heInd N gf z (p1nf4Data z ε P)) P :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_p1heInd z hNf hg hU hK0).comp P hD)
  by_cases h3 : p1heInd N gf z (p1nf4Data z ε P) ∈ tsupport (p1nsSig m)
  swap
  · have e := p1nn_eventually_zero hI.continuousAt h3
      (fun P => crd k (p1heXiM N gf z (p1nf4Data z ε P)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1heGct, show p1nsSig m (p1heInd N gf z (p1nf4Data z ε P')) * _ = 0 from hP',
      mul_zero, mul_zero]
  have hI0 : p1heInd N gf z (p1nf4Data z ε P) ≠ 0 :=
    (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hX : ContDiffAt ℝ ∞ (fun P => p1heXiM N gf z (p1nf4Data z ε P)) P :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_p1heXiM z hNf hg hU hK0 hI0).comp P hD)
  have hXc : ContDiffAt ℝ ∞ (fun P => crd k (p1heXiM N gf z (p1nf4Data z ε P))) P :=
    (LinearMap.toContinuousLinearMap (crd k)).contDiff.contDiffAt.comp P hX
  have hρP : ContDiffAt ℝ ∞ (fun P => ρ (p1nf4LamOf P)) P :=
    (hρ.comp p1nf4LamOf.contDiff).contDiffAt
  have hKP : ContDiffAt ℝ ∞ (fun P => p1nsRK (‖p1nf4Kd N z (p1nf4Data z ε P)‖ ^ 2)) P :=
    contDiff_p1nsRK.contDiffAt.comp P (hK.norm_sq ℝ)
  have hIP : ContDiffAt ℝ ∞ (fun P => p1nsSig m (p1heInd N gf z (p1nf4Data z ε P))) P :=
    (contDiff_p1nsSig m).contDiffAt.comp P hI
  exact hρP.mul (hKP.mul (hIP.mul hXc))

theorem contDiff_p1heGc
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => N q.1 q.2) (κ, y))
    (hg : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => gf q.1 q.2.1 q.2.2) (κ, y, w)) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nf4LamU Λ) (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1heGc N gf z ε ρ m k) :=
  (contDiff_chiP.comp p1nf4PtOf.contDiff).mul (contDiff_p1heGct z ε hNf hg hρ hρs hm k)

/-- **The coefficients of the main-sphere part** as a `P1nsCoef`. -/
def p1heCoef (As : SectionAtlas (E := E2) sphere3 ncMU)
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => N q.1 q.2) (κ, y))
    (hg : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => gf q.1 q.2.1 q.2.2) (κ, y, w)) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nf4LamU Λ) (hm : 0 < m) : P1nsCoef As (Module.finrank ℝ Pa) where
  g i k := p1heGc N gf (As.center i) (As.ε i) ρ m k
  cd i k := contDiff_p1heGc (As.center i) (As.ε i) hNf hg hρ hρs hm k
  g0 i k := p1heGc_zero N gf (As.center i) (As.ε i) ρ m k

end Coef

/-! ## 4. The output blocks -/

section Rep

variable {N : Pa → S2 → S2} {Λ : Set Pa} {gf : Pa → S2 → S2 → S2}
  {As : SectionAtlas (E := E2) sphere3 ncMU}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

/-- **The output blocks represent `ex⁻¹(g(N K))`**: for inputs `X = (κ, v₁, v₂, ·)` with
`v₁ ~ A`, `v₂ ~ ι Z`, `ρ(κ) = 1`, `|K(N_κ y, A(y), Z(y))| = 1` and `1 + ⟪c(y), Y(y)⟫ ≥ 2m` for
all `y`, the output blocks represent `y ↦ ex_y⁻¹(g(N K(N_κ y, A(y), Z(y))))`. -/
theorem p1he_SB_isRep (GB : GlueData (p1nsCst E3 As))
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => N q.1 q.2) (κ, y))
    (hg : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => gf q.1 q.2.1 q.2.2) (κ, y, w))
    {ρ : (Fin (Module.finrank ℝ Pa) → ℝ) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nf4LamU Λ) {m : ℝ} (hm : 0 < m) {κ : Pa} {Af : S2 → E3}
    {Zf : S2 → E2} {X : (p1nsX (Module.finrank ℝ Pa) As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin (Module.finrank ℝ Pa) → ℝ) = p1nf4Enc κ)
    (hX1 : IsRep (A := p1nsCst E3 As) Af X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Zf y)) X.2.2.1)
    (hρ1 : ρ (p1nf4Enc κ) = 1)
    (hK : ∀ y, ‖p1nnKE (N κ y) (Af y) (Zf y)‖ = 1)
    (hmar : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((gf κ y (retr (p1nnKE (N κ y) (Af y) (Zf y))) : S2) : E3)) :
    IsRep (fun y : sphere3.S =>
        p1NLocInv y (gf κ y (retr (p1nnKE (N κ y) (Af y) (Zf y)))))
      (p1nsSB GB δs h0s hmonos (p1heCoef As hNf hg hρ hρs hm) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1heCoef As hNf hg hρ hρs hm) 0 X (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX1 i l,
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX2 i l] with p hp h1p h2p
  change (H.val ((p1nsSB GB δs h0s hmonos _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp]
  set z := As.center i
  set ε := As.ε i
  set y := sphere3.discPt z ε p with hydef
  set Kf := fun y : S2 => p1nnKE (N κ y) (Af y) (Zf y) with hKf
  change discCut p * p1heGc N gf z ε ρ m k _ =
    discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) y z y (p1NLocInv y (gf κ y (retr (Kf y)))))
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin (Module.finrank ℝ Pa) → ℝ) (p1nsV X) i p
    with hPdef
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
  have hInd : 2 * m ≤ p1heInd N gf z (p1nf4Data z ε P) := by
    unfold p1heInd p1heYd
    rw [hKd, hdata]
    exact hmar y
  have hval : crd k (p1heXiM N gf z (p1nf4Data z ε P)) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) y z y (p1NLocInv y (gf κ y (retr (Kf y))))) := by
    unfold p1heXiM p1heYd
    rw [hKd, hdata]
    exact congrArg (crd k) (p1nnRdM_eq z (p1nsPl z ε p) (gf κ y (retr (Kf y))))
  unfold p1heGc p1heGct
  rw [hpt, hchi, hlam, hρ1, hKn, p1nsRK_one (by norm_num), p1nsSig_one hm hInd, hval]
  ring

end Rep

/-! ## 5. The spheres of degree `0` -/

section Gh

variable (Gf : Pa → S2 → E2 → E2) (z : S2) (ε : ℝ)
  (ρ : (Fin (Module.finrank ℝ Pa) → ℝ) → ℝ) {Λ : Set Pa}

/-- The factor of the coefficient after `χ(p)`: `ρ(κ) e_k*(G_{κ,y}(Z))`. -/
def p1heGhct (k : Fin (Module.finrank ℝ E2)) (P : P1nf4PS Pa) : ℝ :=
  ρ (p1nf4LamOf P) * crd k (Gf (p1nf4Data z ε P).1
    ((extChartAt 𝓘(ℝ, E2) z).symm (p1nf4Data z ε P).2.1) (p1nf4Data z ε P).2.2.2)

variable {Gf ρ}

theorem contDiff_p1heGhct
    (hG : ∀ κ ∈ Λ, ∀ y v, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × E2 => Gf q.1 q.2.1 q.2.2) (κ, y, v)) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nf4LamU Λ) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1heGhct Gf z ε ρ k) := by
  refine contDiff_iff_contDiffAt.2 fun P => ?_
  by_cases h1 : p1nf4LamOf P ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1nn_eventually_zero p1nf4LamOf.continuous.continuousAt h1 _
  have hU : (p1nf4Data z ε P).1 ∈ Λ := hρs h1
  have hD := contMDiffAt_p1nf4Data z ε P
  have hin : ∀ d : Pa × E2 × E3 × E2, ContMDiffAt (p1nf4IM Pa)
      (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) ∞
      (fun d : Pa × E2 × E3 × E2 => (d.1, (extChartAt 𝓘(ℝ, E2) z).symm d.2.1, d.2.2.2)) d :=
    fun d => by
    have hx : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ (fun d : Pa × E2 × E3 × E2 => d.2.1) d :=
      contMDiffAt_fst.comp d contMDiffAt_snd
    have hZ : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞ (fun d : Pa × E2 × E3 × E2 => d.2.2.2) d :=
      contMDiffAt_snd.comp d (contMDiffAt_snd.comp d contMDiffAt_snd)
    exact contMDiffAt_fst.prodMk (((contMDiff_s2_symm z).contMDiffAt.comp d hx).prodMk hZ)
  have hg : ContMDiffAt (p1nf4IM Pa) 𝓘(ℝ, E2) ∞
      ((fun q : Pa × S2 × E2 => Gf q.1 q.2.1 q.2.2) ∘ fun d : Pa × E2 × E3 × E2 =>
        (d.1, (extChartAt 𝓘(ℝ, E2) z).symm d.2.1, d.2.2.2)) (p1nf4Data z ε P) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) _ (hG _ hU _ _) (hin _)
  have hX : ContDiffAt ℝ ∞ (fun P => Gf (p1nf4Data z ε P).1
      ((extChartAt 𝓘(ℝ, E2) z).symm (p1nf4Data z ε P).2.1) (p1nf4Data z ε P).2.2.2) P :=
    contMDiffAt_iff_contDiffAt.1 (hg.comp P hD)
  exact (hρ.comp p1nf4LamOf.contDiff).contDiffAt.mul
    ((LinearMap.toContinuousLinearMap (crd (E := E2) k)).contDiff.contDiffAt.comp P hX)

/-- **The coefficients of the composition with `G_{κ,y}` on a sphere of degree `0`.** -/
def p1heGhCoef (As : SectionAtlas (E := E2) sphere3 ncMU)
    (hG : ∀ κ ∈ Λ, ∀ y v, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × E2 => Gf q.1 q.2.1 q.2.2) (κ, y, v)) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nf4LamU Λ) : P1nsCoef As (Module.finrank ℝ Pa) where
  g i k P := chiP (p1nf4PtOf P) * p1heGhct Gf (As.center i) (As.ε i) ρ k P
  cd i k := (contDiff_chiP.comp p1nf4PtOf.contDiff).mul
    (contDiff_p1heGhct (As.center i) (As.ε i) hG hρ hρs k)
  g0 i k := by rw [map_zero, chiP_zero, zero_mul]

/-- **The output blocks represent `y ↦ G_{κ,y}(ξ(y))`**, for inputs `(κ, ·, v₂, ·)` with `v₂`
representing `ι ξ` and `ρ(κ) = 1`. -/
theorem p1he_ghSB_isRep {As : SectionAtlas (E := E2) sphere3 ncMU} (GB : GlueData (p1nsCst E3 As))
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hG : ∀ κ ∈ Λ, ∀ y v, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × E2 => Gf q.1 q.2.1 q.2.2) (κ, y, v)) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nf4LamU Λ) {κ : Pa} {ξ : S2 → E2}
    {X : (p1nsX (Module.finrank ℝ Pa) As δ h0 hmono) 0}
    (hXl : (X.1 : Fin (Module.finrank ℝ Pa) → ℝ) = p1nf4Enc κ)
    (hX2 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (ξ y)) X.2.2.1)
    (hρ1 : ρ (p1nf4Enc κ) = 1) :
    IsRep (A := p1nsCst E2 As) (fun y : sphere3.S => Gf κ y (ξ y))
      (p1nsSB GB δ h0 hmono (p1heGhCoef As hG hρ hρs) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsSB GB δ h0 hmono (p1heGhCoef As hG hρ hρs) 0 X (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX2 i l] with p hp h2p
  change (H.val ((p1nsSB GB δ h0 hmono _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp, p1ns_discRep_cst3]
  set z := As.center i
  set ε := As.ε i
  set y := sphere3.discPt z ε p with hy
  change discCut p * (chiP (p1nf4PtOf _) * p1heGhct Gf z ε ρ k _) = discCut p * crd k (Gf κ y (ξ y))
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set P := p1nsPt GB δ h0 hmono 0 (X.1 : Fin (Module.finrank ℝ Pa) → ℝ) (p1nsV X) i p with hPdef
  have hlam : p1nf4LamOf P = p1nf4Enc κ := by
    funext j
    change (X.1 : Fin (Module.finrank ℝ Pa) → ℝ) j * chiP p = _
    rw [hchi, mul_one, hXl]
  have hpt : p1nf4PtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hZv : p1nf4ZOf P = ξ y := by
    refine p1nf4ZOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δ h0 hmono 0 X.2.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h2p l, hchi, one_mul]
  have hd1 : (p1nf4Data z ε P).1 = κ := by
    unfold p1nf4Data
    rw [hlam, ContinuousLinearEquiv.symm_apply_apply]
  have hd2 : (extChartAt 𝓘(ℝ, E2) z).symm (p1nf4Data z ε P).2.1 = y := by
    unfold p1nf4Data
    rw [hpt]; rfl
  have hd3 : (p1nf4Data z ε P).2.2.2 = ξ y := hZv
  have hG' : Gf (p1nf4Data z ε P).1 ((extChartAt 𝓘(ℝ, E2) z).symm (p1nf4Data z ε P).2.1)
      (p1nf4Data z ε P).2.2.2 = Gf κ y (ξ y) := by
    rw [hd1, hd3]
    exact congrArg (fun w => Gf κ w (ξ y)) hd2
  unfold p1heGhct
  rw [hpt, hchi, hlam, hρ1, one_mul, one_mul]
  exact congrArg (fun w : E2 => discCut p * crd k w) hG'

end Gh

end GWMemoir
