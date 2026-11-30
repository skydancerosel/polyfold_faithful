import GWMemoir.SaQFredN
import GWMemoir.SaUnifInj

/-!
# The neck blocks and the glued function `⊕_a η` on `Z_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, pp. 45–49 (the gluing
`⊕_a`, the anti-gluing `⊖̂_a`, and `h^± = c + r^±`), with the neck coordinates of the standard
disks of two spheres joined at a node.

## The neck charts and the disc coordinates

For an atlas with the standard neck charts (`IsStdNeck`) and all shifts `s₀ⱼ = 1`
(`saU_exists_glueAtlas_one`), the neck chart of the node `x` read in polar coordinates and shifted
by `s₀ = 1` is the coordinate `σ_x` of `nodeU_stdDisks`: `σ_x(s, t) = σ(s + 1, t)` (`saU_σx`), and
in the same way `σ_y(s, t) = σ(-s + 1, -t)` (`saU_σy`).  So the neck block of a section `η` at
`x` is `β⁺(s) (η(σ_x(s, t)) - η(x))`, and the reflected block at `y` is
`β⁺(R - s) (η(σ_y(s - R, t - ϑ)) - η(x))` for a section with matching values.

## Main results

* **`saQM_glWP`**, **`saQM_glWN`**: the two halves `r⁺` and `τr⁻` of the neck blocks of a section,
  almost everywhere on `ℝ × S¹`.
* **`saQM_glGlueW`**: on `[1, R - 1] × S¹`, `glGlueW` of the blocks of `η` is almost everywhere
  `⊕_a(η ∘ σ_x, η ∘ σ_y) - η(x)` in every coordinate.
* **`saQM_glAntiW`**: on `[1, R - 1] × S¹`, `glAntiW` of the blocks is almost everywhere
  `⊖̂_a(η ∘ σ_x, η ∘ σ_y) + (1 - 2β_a) η(x)` in every coordinate.
* **`saQM_glGlueW_neck`**, **`saQM_glAntiW_neck`**: the same on the whole neck `[0, R] × S¹` for
  `R ≥ 4`; for `⊕_a(h)` with the factor `β⁺(s) β⁺(R - s)` of the cut-offs of the neck blocks,
  which is `1` on `[1, R - 1]`, and for `⊖_a(h)` with no factor, since `β_a - 1` and `β_a`
  vanish on the end strips where the cut-off blocks are not `1`.
* **`saQM_section_neck`**: for a point `(a, η)` of `O_q` with `a ≠ 0`, the section, its matching
  values, the glued map `w_a = exp_q(⊕_a η)` on `Z_a`, the two matches above, and the two
  equations (4.18) with `J(q)` read in the chart at `q`.
* **`saQM_witness_nonconst`**: on `Q = ℝ²` with `J = ncAnyWit` at `q = 0`, an atlas with the
  standard neck charts and all `s₀ⱼ = 1`, and a point of `O_q` with `a ≠ 0` at which all of this
  holds; `J` takes two different values inside the ball on which `J̃ = J`.

## Reading

On `(1, R - 1) × S¹` the first equation (4.18) is the equation
`⊕̂_a f̃(a, η) = ½ (∂_s + J(q) ∂_t) ⊕_a η`, with the derivatives taken in the weak sense of the
Sobolev element whose values there are the coordinates of `⊕_a η - η(x)`: the constant `η(x)`
has no derivative.  The second is the same reading for `⊖_a η`.

## What this file leaves open

* On `[0, 1] × S¹` and `[R - 1, R] × S¹` the cut-off `β⁺` of the neck blocks is not `1`, so there
  `⊕_a(h)` is `β⁺(s) β⁺(R - s) (⊕_a η - η(x))`; the equations (4.18) are stated on
  `(1, R - 1) × S¹`, as in `GWMemoir.GlueEquations`.
* The anti-glued map `⊖_a` of the memoir subtracts the circle average `av_a`; here it is matched
  through `⊖̂_a` and the constant `η(x)`, and the remaining constant `c'` is in `glDbarAnti`.
* The weak derivatives are those of the Sobolev elements; reading them as derivatives of the
  function `⊕_a η` on the open strip is not part of this file.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "st" => Real.smoothTransition
local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

/-! ## 1. The neck blocks in the disc coordinates -/

/-- The coordinates of the hat anti-glued function on `[0, R] × S¹`, in the polar coordinates of
the necks. -/
lemma saQM_antiHat_coord {β : ℝ → ℝ} {R : ℝ} (ϑ : ℝ) (η : twoSpheres.S → E)
    (k : Fin (Module.finrank ℝ E)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) R) (t : ℝ) :
    crd k (antiHat β R ϑ (nodeU_pair nodeU_stdDisks η) (s, (t : S1))) =
      -(1 - βa β R s) * crd k (η (PX (s + 1, t))) +
        βa β R s * crd k (η (PY (-(s - R) + 1, -(t - ϑ)))) := by
  change crd k (-(1 - βa β R s) • extP (η ∘ nodeU_stdDisks.σx) (s, (t : S1)) +
    βa β R s • extN (η ∘ nodeU_stdDisks.σy) (Neck.sh R ϑ (s, (t : S1)))) = _
  have e : Neck.sh R ϑ (s, (t : S1)) = (s - R, ((t - ϑ : ℝ) : S1)) := by
    simp [Neck.sh]
  rw [extP_of_nonneg _ hs.1, e, extN_of_nonpos _ (by linarith [hs.2])]
  simp only [Function.comp_apply]
  rw [saU_σx, saU_σy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

section Link

variable {p : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => p)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The block `r⁺` in the coordinate `σ_x`**: for the standard neck charts with `s₀ⱼ = 1`, the
neck block of `η` at the node `x` is `β⁺(s) (η(σ_x(s, t)) - η(x))` almost everywhere. -/
lemma saQM_glWP (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) {v : (blocks A δ h0 hmono) 0}
    {η : Section E twoSpheres} (hr : IsRep η v) (k : Fin (Module.finrank ℝ E)) :
    (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (glWP δ h0 hmono (glNodeX A) 0 k v) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => st x.1 * (crd k (η (PX (x.1 + 1, x.2))) - crd k (η nodeU_x)) := by
  have hX : A.node (glNodeX A) = Sum.inl (pt 2) := saU_node_x
  have hhol : A.hol (glNodeX A) = nodeChart (Sum.inl (pt 2)) := by rw [hA, hX]
  have e : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (glWP δ h0 hmono (glNodeX A) 0 k v) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => st x.1 * (crd k (η (twoSpheres.polar (A.hol (glNodeX A))
        (x.1 + A.s0 (glNodeX A), x.2))) - crd k (η (A.node (glNodeX A)))) :=
    (hr.2 (glNodeX A) k).2.trans (Eventually.of_forall fun x => neckRep_const _ k η x)
  filter_upwards [e] with x ex
  rw [ex, hhol, h1, hX]

/-- **The block `τr⁻` in the coordinate `σ_y`**: for the standard neck charts with `s₀ⱼ = 1` and a
section with matching values, the reflected neck block of `η` at the node `y` is
`β⁺(R - s) (η(σ_y(s - R, t - ϑ)) - η(x))` almost everywhere. -/
lemma saQM_glWN (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) {v : (blocks A δ h0 hmono) 0}
    {η : Section E twoSpheres} (hr : IsRep η v) (hm : IsMatchingSection twoSpheres η) (R ϑ : ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (glWN δ h0 hmono R ϑ (glNodeY A) 0 k v) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => st (R - x.1) *
        (crd k (η (PY (-(x.1 - R) + 1, -(x.2 - ϑ)))) - crd k (η nodeU_x)) := by
  have hY : A.node (glNodeY A) = Sum.inr (pt 2) := saU_node_y
  have hhol : A.hol (glNodeY A) = nodeChart (Sum.inr (pt 2)) := by rw [hA, hY]
  have e : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (neckWL δ h0 hmono 0 (glNodeY A, k) v) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => st x.1 * (crd k (η (twoSpheres.polar (A.hol (glNodeY A))
        (x.1 + A.s0 (glNodeY A), x.2))) - crd k (η (A.node (glNodeY A)))) :=
    (hr.2 (glNodeY A) k).2.trans (Eventually.of_forall fun x => neckRep_const _ k η x)
  have h2 := (measurePreserving_rfT R ϑ).quasiMeasurePreserving.ae_eq_comp e
  filter_upwards [val_reflH R ϑ (neckWL δ h0 hmono 0 (glNodeY A, k) v), h2] with x e1 e2
  change valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (reflH R ϑ (neckWL δ h0 hmono 0 (glNodeY A, k) v))
    x = _
  rw [e1]
  simp only [Function.comp_apply] at e2
  rw [e2]
  obtain ⟨n, hn⟩ := Neck.rot_int x.2 ϑ
  have hP : PY (R - x.1 + 1, ϑ - x.2 + n) = PY (-(x.1 - R) + 1, -(x.2 - ϑ)) := by
    rw [polar_nodeChart_inr, polar_nodeChart_inr, expPolar_add_int]
    congr 4 <;> ring
  simp only [rfT, hn, hhol, h1, hY]
  rw [← saU_match hm, hP]

/-- **`⊕_a(h)` is `⊕_a η` on `[1, R - 1] × S¹`**: for the standard neck charts with `s₀ⱼ = 1` and a
section `η` with matching values represented by `v`, the element `glGlueW` of the neck blocks of
`v` is, almost everywhere on `[1, R - 1] × S¹`, the coordinate of the glued function
`⊕_a(η ∘ σ_x, η ∘ σ_y)` less the constant `η(x)`. -/
theorem saQM_glGlueW {β : ℝ → ℝ} (hβ : IsCutoff β) (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
    {v : (blocks A δ h0 hmono) 0} {η : Section E twoSpheres} (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η) (R ϑ : ℝ) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, ∀ z : Zcyl R, z.1.1 = x.1 → z.2 = (x.2 : S1) → 1 ≤ x.1 → x.1 ≤ R - 1 →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glGlueW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v) x =
        crd k (glue β R ϑ (nodeU_pair nodeU_stdDisks η) z) - crd k (η nodeU_x) := by
  have hadd : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
      (glGlueW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => βa β R x.1 * valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glWP δ h0 hmono (glNodeX A) 0 k v) x +
        (1 - βa β R x.1) * valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glWN δ h0 hmono R ϑ (glNodeY A) 0 k v) x :=
    val_mulHL_add (Neck.m1 hβ R (3 + 0)) (Neck.m2 hβ R (3 + 0)) _ _
  filter_upwards [hadd, saQM_glWP hA h1 hr k, saQM_glWN hA h1 hr hm R ϑ k] with x e1 e2 e3
  rintro ⟨⟨s, hs⟩, t⟩ hz1 hz2 hx1 hx2
  simp only at hz1 hz2
  subst hz1 hz2
  rw [e1, e2, e3, Real.smoothTransition.one_of_one_le hx1,
    Real.smoothTransition.one_of_one_le (by linarith), one_mul, one_mul, saU_glue_coord]
  ring

/-- **`⊖_a(h)` is `⊖̂_a η` on `[1, R - 1] × S¹`, up to the constant**: for the standard neck
charts with `s₀ⱼ = 1` and a section `η` with matching values represented by `v`, the element
`glAntiW` of the neck blocks of `v` is, almost everywhere on `[1, R - 1] × S¹`, the coordinate of
the hat anti-glued function `⊖̂_a(η ∘ σ_x, η ∘ σ_y)` plus `(1 - 2β_a) η(x)`. -/
theorem saQM_glAntiW {β : ℝ → ℝ} (hβ : IsCutoff β) (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
    {v : (blocks A δ h0 hmono) 0} {η : Section E twoSpheres} (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η) (R ϑ : ℝ) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, 1 ≤ x.1 → x.1 ≤ R - 1 →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glAntiW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v) x =
        crd k (antiHat β R ϑ (nodeU_pair nodeU_stdDisks η) (x.1, (x.2 : S1))) +
          (1 - 2 * βa β R x.1) * crd k (η nodeU_x) := by
  have hadd : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
      (glAntiW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => (βa β R x.1 - 1) * valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glWP δ h0 hmono (glNodeX A) 0 k v) x +
        βa β R x.1 * valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glWN δ h0 hmono R ϑ (glNodeY A) 0 k v) x :=
    val_mulHL_add (Neck.m5 hβ R (3 + 0)) (Neck.m1 hβ R (3 + 0)) _ _
  filter_upwards [hadd, saQM_glWP hA h1 hr k, saQM_glWN hA h1 hr hm R ϑ k] with x e1 e2 e3 hx1 hx2
  rw [e1, e2, e3, Real.smoothTransition.one_of_one_le hx1,
    Real.smoothTransition.one_of_one_le (by linarith), one_mul, one_mul,
    saQM_antiHat_coord ϑ η k ⟨by linarith, by linarith⟩]
  ring

/-- **`⊕_a(h)` on the whole neck `Z_a`**: for `R ≥ 4`, the element `glGlueW` of the neck blocks
is, almost everywhere on `[0, R] × S¹`, the coordinate of `⊕_a η - η(x)` times the two cut-offs
`β⁺(s) β⁺(R - s)` of the neck blocks; they equal `1` on `[1, R - 1]`. -/
theorem saQM_glGlueW_neck {β : ℝ → ℝ} (hβ : IsCutoff β) (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) {v : (blocks A δ h0 hmono) 0} {η : Section E twoSpheres}
    (hr : IsRep η v) (hm : IsMatchingSection twoSpheres η) {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, ∀ z : Zcyl R, z.1.1 = x.1 → z.2 = (x.2 : S1) →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glGlueW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v) x =
        st x.1 * st (R - x.1) *
          (crd k (glue β R ϑ (nodeU_pair nodeU_stdDisks η) z) - crd k (η nodeU_x)) := by
  have hadd : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
      (glGlueW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => βa β R x.1 * valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glWP δ h0 hmono (glNodeX A) 0 k v) x +
        (1 - βa β R x.1) * valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glWN δ h0 hmono R ϑ (glNodeY A) 0 k v) x :=
    val_mulHL_add (Neck.m1 hβ R (3 + 0)) (Neck.m2 hβ R (3 + 0)) _ _
  filter_upwards [hadd, saQM_glWP hA h1 hr k, saQM_glWN hA h1 hr hm R ϑ k] with x e1 e2 e3
  rintro ⟨⟨s, hs⟩, t⟩ hz1 hz2
  simp only at hz1 hz2
  subst hz1 hz2
  rw [e1, e2, e3, saU_glue_coord]
  rcases le_or_gt x.1 1 with hs1 | hs1
  · rw [βa_one hβ (by linarith), Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ R - x.1)]
    ring
  rcases le_or_gt (R - 1) x.1 with hs2 | hs2
  · rw [βa_zero hβ (by linarith), Real.smoothTransition.one_of_one_le hs1.le]
    ring
  rw [Real.smoothTransition.one_of_one_le hs1.le,
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ R - x.1)]
  ring

/-- **`⊖_a(h)` on the whole neck `Z_a`**: for `R ≥ 4`, the element `glAntiW` of the neck blocks
is, almost everywhere on `[0, R] × S¹`, the coordinate of `⊖̂_a η + (1 - 2β_a) η(x)`: on the end
strips the factor `β_a - 1` or `β_a` in front of the cut-off block vanishes. -/
theorem saQM_glAntiW_neck {β : ℝ → ℝ} (hβ : IsCutoff β) (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) {v : (blocks A δ h0 hmono) 0} {η : Section E twoSpheres}
    (hr : IsRep η v) (hm : IsMatchingSection twoSpheres η) {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, 0 ≤ x.1 → x.1 ≤ R →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glAntiW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v) x =
        crd k (antiHat β R ϑ (nodeU_pair nodeU_stdDisks η) (x.1, (x.2 : S1))) +
          (1 - 2 * βa β R x.1) * crd k (η nodeU_x) := by
  have hadd : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
      (glAntiW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => (βa β R x.1 - 1) * valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glWP δ h0 hmono (glNodeX A) 0 k v) x +
        βa β R x.1 * valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glWN δ h0 hmono R ϑ (glNodeY A) 0 k v) x :=
    val_mulHL_add (Neck.m5 hβ R (3 + 0)) (Neck.m1 hβ R (3 + 0)) _ _
  filter_upwards [hadd, saQM_glWP hA h1 hr k, saQM_glWN hA h1 hr hm R ϑ k] with x e1 e2 e3 hx0 hxR
  rw [e1, e2, e3, saQM_antiHat_coord ϑ η k ⟨hx0, hxR⟩]
  rcases le_or_gt x.1 1 with hs1 | hs1
  · rw [βa_one hβ (by linarith), Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ R - x.1)]
    ring
  rcases le_or_gt (R - 1) x.1 with hs2 | hs2
  · rw [βa_zero hβ (by linarith), Real.smoothTransition.one_of_one_le hs1.le]
    ring
  rw [Real.smoothTransition.one_of_one_le hs1.le,
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ R - x.1)]
  ring

end Link

/-! ## 2. The nonlinear section over `O_q` on the neck, with `⊕_a η` -/

section Section

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (J : AlmostComplexStructure E Q) (q : Q)

local notation "SE" => secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG (saQRadJ J q)
local notation "FN" => N.fN hsm G δ h0 hmono hA hδ hδ0 hG

/-- **The nonlinear section over `O_q` on the neck of `Z_a`, with `⊕_a η`**: for the standard neck
charts with all shifts `s₀ⱼ = 1` and a point `(a, v)` of `O_q` with `a ≠ 0`, `v` represents a
section `η` with matching values and values in the chart at `q`; on `Z_a` the glued map into `Q`
is `exp_q(⊕_a η)`; on `[1, R - 1] × S¹` the elements `⊕_a(h)`, `⊖_a(h)` of the neck blocks are
almost everywhere `⊕_a η - η(x)` and `⊖̂_a η + (1 - 2β_a) η(x)`; and `⊕̂_a`, `⊖̂_a` of
`f̃(a, η)` satisfy the two equations (4.18) on `(1, R - 1) × S¹` with `J(q)` read in the chart
at `q`. -/
theorem saQM_section_neck (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ) {a : ℂ}
    (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0) {v : (blocks A δ h0 hmono) 0}
    (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v) :
    ∃ η : Section E twoSpheres, IsRep η v ∧ IsMatchingSection twoSpheres η ∧
      NodeQSmall q η ∧
      (∀ z : Zcyl (glLength a),
        nodeQ_glued q nodeU_stdDisks stdCutoff a η (Sum.inr z) =
          nodeQ_exp q (glue stdCutoff (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks η) z)) ∧
      ∀ k : Fin (Module.finrank ℝ E),
        (∀ᵐ y ∂cyl, ∀ z : Zcyl (glLength a), z.1.1 = y.1 → z.2 = (y.2 : S1) → 1 ≤ y.1 →
          y.1 ≤ glLength a - 1 →
          valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (glGlueW δ h0 hmono isCutoff_stdCutoff
              (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k v) y =
            crd k (glue stdCutoff (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks η) z) -
              crd k (η nodeU_x)) ∧
        (∀ᵐ y ∂cyl, 1 ≤ y.1 → y.1 ≤ glLength a - 1 →
          valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (glAntiW δ h0 hmono isCutoff_stdCutoff
              (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k v) y =
            crd k (antiHat stdCutoff (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks η)
                (y.1, (y.2 : S1))) +
              (1 - 2 * βa stdCutoff (glLength a) y.1) * crd k (η nodeU_x)) ∧
        Van (Ioo 1 (glLength a - 1))
          (valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
            (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
                (glNodeY A) 0 k (FN ((x.1 : OO) : (linFamDom SE) 0)).1 -
              (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (qJMat J q q) (glGlueW δ h0 hmono
                isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0) k v)) ∧
        Van (Ioo 1 (glLength a - 1))
          (valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
            (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
                (glNodeY A) 0 k (FN ((x.1 : OO) : (linFamDom SE) 0)).1 -
              glDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
                (glNodeY A) 0 (qJMat J q q) k v)) := by
  have hmem : ((x.1 : OO) : (linFamDom SE) 0).2.1 ∈ sectionSpace A δ h0 hmono :=
    (ScBanach.mem_levelSub _).1 ((x.1 : OO) : (linFamDom SE) 0).2.2
  obtain ⟨η, hc, hm, hr, -⟩ := saGood_of_mem A δ h0 hmono hA hmem
  have ha0 := (mem_saBU_of_mem_saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG x.1.2).trans_le
    (saA2_le_a0 hG)
  subst hxa hxv
  refine ⟨η, hr, hm, fun y => (saQ_norm_lt hc hr x.2 y).trans (saQExtRad_lt J q),
    fun z => nodeQ_glued_neck q nodeU_stdDisks stdCutoff _ _ z, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact saQM_glGlueW isCutoff_stdCutoff hA h1 hr hm _ _ k
  · exact saQM_glAntiW isCutoff_stdCutoff hA h1 hr hm _ _ k
  · exact saQN_glue N hsm G δ h0 hmono hA hδ hδ0 hG J q hND ha ha0 _ k
  · exact saQN_antiGlue N hsm G δ h0 hmono hA hδ hδ0 hG J q hND ha ha0 _ k

end Section

/-! ## 3. The witness -/

/-- **Witness with the standard neck charts, `s₀ⱼ = 1`, `a ≠ 0` and `J` nonconstant in the
chart**: on `Q = ℝ²` with `J = ncAnyWit` at `q = 0`, there are an atlas with the standard neck
charts and all shifts `s₀ⱼ = 1`, gluing data, data `N` with `N.D = J̃` and `u = 0`, and a point
`(a, v)` of `O_q` with `a ≠ 0`; `v` represents a section `η` with matching values whose element
`⊕_a(h)` is almost everywhere `⊕_a η - η(x)` on `[1, R - 1] × S¹`; and `J` takes two different
values inside the ball on which `J̃ = J`. -/
theorem saQM_witness_nonconst :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (_ : ∀ j, A.s0 j = 1)
      (N : NcNodeData NcJR2 A)
      (x : saNlOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
        nodeWeights_spec.2.2 nodeWeights_spec.1 hG (saQRadJ ncAnyWit.acs (0 : NcJR2)))
      (a : ℂ) (v : (blocks A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1) 0),
      N.D = saQExt ncAnyWit.acs (0 : NcJR2) ∧ N.u = 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1 = a ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).2.1 = v ∧
      a ≠ 0 ∧
      (∃ η : Section NcJR2 twoSpheres, IsRep η v ∧ IsMatchingSection twoSpheres η ∧
        ∀ k : Fin (Module.finrank ℝ NcJR2),
          ∀ᵐ y ∂cyl, ∀ z : Zcyl (glLength a), z.1.1 = y.1 → z.2 = (y.2 : S1) → 1 ≤ y.1 →
            y.1 ≤ glLength a - 1 →
            valCLM (3 + 0) (δ_nonneg nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 0)
                (glGlueW nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
                  isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k v) y =
              crd k (glue stdCutoff (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks η) z) -
                crd k (η nodeU_x)) ∧
      ∃ w : NcJR2, ‖w‖ < saQExtRad ncAnyWit.acs (0 : NcJR2) ∧
        ncAnyWit.acs.J w ≠ ncAnyWit.acs.J 0 ∧ N.D.acs.J w ≠ N.D.acs.J 0 := by
  obtain ⟨A, hA, h1, hG, hsm, ⟨G⟩, -⟩ := saU_exists_glueAtlas_one (E := NcJR2) (0 : NcJR2)
  obtain ⟨N, hND, -, -, -⟩ :=
    NcNodeData.nreg_exists_ncNodeData hA (saQExt ncAnyWit.acs (0 : NcJR2)) ncNodeE
  set a₀ : ℂ := ((saA2 hG / 2 : ℝ) : ℂ)
  have hpos := saA2_pos hG
  have ha₀ : ‖a₀‖ = saA2 hG / 2 := by
    simp only [a₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hpos)]
  have ha₀0 : a₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at ha₀; linarith
  set SE := secScN N.withZero.D.acs hsm G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
  have hO : ((a₀, 0) : (linFamDom SE) 0) ∈ saO N.withZero.D.acs hsm G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG :=
    (mem_saO_iff _ hsm G _ _ _ hA _ _ hG _).2 ⟨by
      change ‖a₀‖ < saA2 hG
      rw [ha₀]; linarith, map_zero _⟩
  let x : saNlOr N.withZero hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG (saQRadJ ncAnyWit.acs (0 : NcJR2)) :=
    ⟨⟨(a₀, 0), hO⟩, by
      change ‖(0 : SE 0)‖ < _
      rw [norm_zero]; exact saQRadJ_pos _ _⟩
  obtain ⟨η, hr, hm, -, -, hW⟩ := saQM_section_neck N.withZero hsm G nodeWeights
    nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
    ncAnyWit.acs (0 : NcJR2) h1 hND x rfl ha₀0 rfl
  obtain ⟨w, hw, hne, hne'⟩ := saQA_ncAnyWit_nonconst
  exact ⟨A, hsm, G, hA, hG, h1, N.withZero, x, a₀, _, hND, rfl, rfl, rfl, ha₀0,
    ⟨η, hr, hm, fun k => (hW k).1⟩, w, hw, hne, hND ▸ hne'⟩

end GWMemoir
