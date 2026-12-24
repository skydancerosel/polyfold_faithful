import GWMemoir.General.LiftedFormNeckCoefficients

/-!
# The transition between two lifted families in the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, the proof of Proposition 3.39,
pp. 96–98.  The vectors `∂_s`, `∂_t` under a map between two glued surfaces, in the coordinates `(s, t)` of the necks.

* `mdifferentiableAt_neckPt`, `mfderiv_neckPt`: the derivative of `(s, t) ↦ neckPt x (s, t)`;
* **`pullForm_neckPt`**: `(Z ∘ Tg)(∂_s) = ∂_sσ₁ Z(∂_s) + ∂_sσ₂ Z(∂_t)` for a map `g` which is `σ` in the necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck GWMemoir.Comp51

noncomputable section

namespace GWMemoir.General

open HolAtlas GWMemoir.P1soHolChart SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

private instance finrankE2N : Fact (Module.finrank ℝ E2 = 2) := ⟨by simp [E2]⟩

/-! ## 1. The vectors `∂_s`, `∂_t` in a neck -/

section Vectors

variable {m n : ℕ} {S : NodalSurface m} {S' : NodalSurface n} {u : S.S → Q} {u' : S'.S → Q}
  {A : HolAtlas (E := E) S u} {A' : HolAtlas (E := E) S' u'} {𝒟 : SmallDiskStructure S} {𝒟' : SmallDiskStructure S'}

/-- The points of the neck depend differentiably on `(s, t)`. -/
lemma mdifferentiableAt_neckPt (x : nodalPts S) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (A.neckPt x) p :=
  ((A.neck_hol x).mdiff_symm (A.mem_neck_target (x := x) hp)).comp p
    (areaP_hasFDerivAt_expPolar p).differentiableAt.mdifferentiableAt

/-- The derivative of `(s, t) ↦ neckPt x (s, t)`. -/
lemma mfderiv_neckPt (x : nodalPts S) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (v : ℝ × ℝ) :
    (show ℝ × ℝ →L[ℝ] E2 from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (A.neckPt x) p) v =
      v.1 • Dsymm (A.neck x) (expPolar p) (dPolar p) +
        v.2 • Dsymm (A.neck x) (expPolar p) (Complex.I * dPolar p) := by
  have a1 := (areaP_hasFDerivAt_expPolar p).differentiableAt.mdifferentiableAt
  have h1 := mfderiv_comp p ((A.neck_hol x).mdiff_symm (A.mem_neck_target (x := x) hp)) a1
  have h2 : (show ℝ × ℝ →L[ℝ] E2 from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (A.neckPt x) p) v =
      Dsymm (A.neck x) (expPolar p) ((expPolar p • areaPLin) v) := by
    have h3 := congrArg (fun T : ℝ × ℝ →L[ℝ] E2 => T v) h1
    refine h3.trans ?_
    change Dsymm (A.neck x) (expPolar p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) expPolar p v) = _
    rw [mfderiv_eq_fderiv, (areaP_hasFDerivAt_expPolar p).fderiv]
    rfl
  rw [h2, ← map_smul, ← map_smul, ← map_add]
  congr 1
  rw [ContinuousLinearMap.smul_apply, areaPLin_apply, dPolar]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

/-- **The pull-back in the coordinates of the necks.**  If `g : S'_{c'} → S_c` is `σ` in the coordinates of two
necks, then `(Z ∘ Tg)(∂_s) = ∂_sσ₁ Z(∂_s) + ∂_sσ₂ Z(∂_t)`. -/
theorem pullForm_neckPt {c : PlumbingPar S} {c' : PlumbingPar S'} {g : 𝒟'.Glued c' → 𝒟.Glued c}
    (Z : 𝒟.Glued c → E2 →L[ℝ] E) {Z' : 𝒟'.Glued c' → E2 →L[ℝ] E} {x : nodalPts S} {x' : nodalPts S'}
    {σ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hσp : 0 ≤ (σ p).1)
    (hd : A.neckPt x (σ p) ∈ 𝒟.dom c) (hd' : A'.neckPt x' p ∈ 𝒟'.dom c')
    (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (𝒟'.proj c' (A'.neckPt x' p)))
    (hZ : Z' (𝒟'.proj c' (A'.neckPt x' p)) = (Z (g (𝒟'.proj c' (A'.neckPt x' p)))).comp
      (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (𝒟'.proj c' (A'.neckPt x' p))))
    (hσ : DifferentiableAt ℝ σ p)
    (he : ∀ᶠ t in 𝓝 p, 𝒟.proj c (A.neckPt x (σ t)) = g (𝒟'.proj c' (A'.neckPt x' t))) :
    𝒟'.pullForm c' Z' (A'.neckPt x' p) (Dsymm (A'.neck x') (expPolar p) (dPolar p)) =
      (fderiv ℝ σ p (1, 0)).1 • 𝒟.pullForm c Z (A.neckPt x (σ p))
          (Dsymm (A.neck x) (expPolar (σ p)) (dPolar (σ p))) +
        (fderiv ℝ σ p (1, 0)).2 • 𝒟.pullForm c Z (A.neckPt x (σ p))
          (Dsymm (A.neck x) (expPolar (σ p)) (Complex.I * dPolar (σ p))) := by
  have b1 := mdifferentiableAt_neckPt (A := A) x hσp
  have b1' := mdifferentiableAt_neckPt (A := A') x' hp
  have b2 := GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c) hd
  have b2' := GluingRel.mdifferentiableAt_proj (G := 𝒟'.plumb c') hd'
  have a1 := mfderiv_comp p (b2.comp (σ p) b1) hσ.mdifferentiableAt
  have a2 := mfderiv_comp p (hg.comp (A'.neckPt x' p) b2') b1'
  have a3 : ((𝒟.proj c ∘ A.neckPt x) ∘ σ) =ᶠ[𝓝 p] ((g ∘ 𝒟'.proj c') ∘ A'.neckPt x') := he
  rw [a3.mfderiv_eq] at a1
  have a4 := a2.symm.trans a1
  have a5 := he.self_of_nhds
  have c1 := mfderiv_comp (σ p) b2 b1
  have c2 := mfderiv_comp (A'.neckPt x' p) hg b2'
  have a6 := congrArg (fun L : ℝ × ℝ →L[ℝ] E2 => L (1, 0)) a4
  have e1 : (show ℝ × ℝ →L[ℝ] E2 from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (A'.neckPt x') p) (1, 0) =
      Dsymm (A'.neck x') (expPolar p) (dPolar p) := by rw [mfderiv_neckPt x' hp]; simp
  set w := fderiv ℝ σ p (1, 0) with hw
  have a7 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (𝒟'.proj c' (A'.neckPt x' p))
      ((𝒟'.plumb c').dproj (A'.neckPt x' p) (Dsymm (A'.neck x') (expPolar p) (dPolar p))) =
      (𝒟.plumb c).dproj (A.neckPt x (σ p))
        ((show ℝ × ℝ →L[ℝ] E2 from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (A.neckPt x) (σ p)) w) := by
    have l1 := congrArg (fun L : E2 →L[ℝ] E2 => L ((show ℝ × ℝ →L[ℝ] E2 from
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (A'.neckPt x') p) (1, 0))) c2
    have l2 := congrArg (fun L : ℝ × ℝ →L[ℝ] E2 => L w) c1
    have l3 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) σ p : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0) = w := by
      rw [mfderiv_eq_fderiv]; rfl
    have l4 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (𝒟.proj c ∘ A.neckPt x) (σ p) : ℝ × ℝ →L[ℝ] E2)
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) σ p : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0)) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (𝒟.proj c ∘ A.neckPt x) (σ p) : ℝ × ℝ →L[ℝ] E2) w := by rw [l3]
    rw [e1] at l1
    refine l1.symm.trans (Eq.trans ?_ l2)
    refine Eq.trans ?_ (a6.trans l4)
    exact congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ 𝒟'.proj c') (A'.neckPt x' p) : E2 →L[ℝ] E2) e1.symm
  rw [mfderiv_neckPt x hσp] at a7
  have a8 := fun (T : E2 →L[ℝ] E) (r₁ r₂ : ℝ) (V₁ V₂ : E2) =>
    show T (r₁ • V₁ + r₂ • V₂) = r₁ • T V₁ + r₂ • T V₂ by rw [map_add, map_smul, map_smul]
  refine Eq.trans ?_ (a8 (𝒟.pullForm c Z (A.neckPt x (σ p))) w.1 w.2 _ _)
  refine (congrArg (fun T : E2 →L[ℝ] E => T ((𝒟'.plumb c').dproj (A'.neckPt x' p)
    (Dsymm (A'.neck x') (expPolar p) (dPolar p)))) hZ).trans ?_
  refine (congrArg (Z (g (𝒟'.proj c' (A'.neckPt x' p)))) a7).trans ?_
  exact congrArg (fun z => (Z z : E2 →L[ℝ] E) ((𝒟.plumb c).dproj (A.neckPt x (σ p)) _)) a5.symm

end Vectors

end GWMemoir.General
