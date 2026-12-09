import GWMemoir.Torus4NodeFibRep
import GWMemoir.TorusFibre

/-!
# The zeros of `∂̄_J` on the nodal fibre `a = 0` of the four-point family on the torus

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (p. 101, `∂̄_J`;
Proposition 4.23, p. 118, at `a = 0`) and (4.4)–(4.6) (pp. 103–104, the filled section at
`a = 0` is the linearization `D` at the constant map), on the flat torus `Q = T^{2n} = E / Λ`
with `J = J₀` constant (`GWMemoir.TorusTarget`, `GWMemoir.Torus4Node`).

At `a = 0` the object `Ψ(0, η)` is `π ∘ (φ_q(q) + η)` on `twoSpheres` (`torus4Node_glued0`), and
`fGlue(0, η) = D η` (`fGlue_zero`).

* `t4nz_mfderiv_pi`, `t4nz_mfderiv`: `T(π ∘ (c + f)) = T f` at every point where `f` is
  continuous (the charts of `T^{2n}` are translations; where `f` is not differentiable, neither
  is `π ∘ (c + f)`).
* `t4nz_dbar_glued0`: `∂̄_{J₀}(π ∘ (φ_q(q) + η)) = ½ (dη + J₀ ∘ dη ∘ j)` on `twoSpheres`.
* **`t4n_zeros_zero`**: for `p = (0, η)` in `O_q`, `∂̄_{J₀} Ψ(p) = 0 ↔ fGlue(p) = 0`.  The
  representative of `½ (dη + J₀ dη j)` is `D η` (`isFormRep_linOpN`); representatives are unique
  (`IsFormRep.unique`), and `D η` of representative `0` forces `η` constant
  (`eq_const_of_isFormRep_zero`, Liouville on the two spheres).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold
open Neck (isCutoff_stdCutoff)

/-! ### 1. `T(π ∘ (c + f)) = T f` -/

section Deriv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : TorusLattice E) {m : ℕ} {X : NodalSurface m}

/-- **`T(π ∘ f) = T f` wherever `f` is continuous**: near `f(y)`, `f` is a chart of `T^{2n}`
composed with `π ∘ f`, up to a constant, so `f` and `π ∘ f` are differentiable at the same
points. -/
lemma t4nz_mfderiv_pi {f : X.S → E} {y : X.S} (hc : ContinuousAt f y) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (torusPi L ∘ f) y = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f y := by
  by_cases hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) f y
  · exact torus_mfderiv_comp L hf
  have hπn : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (torusPi L ∘ f) y := by
    intro hπ
    apply hf
    set z₀ := f y
    set k := torusLift L (torusPi L z₀) - z₀ with hk
    have hev : (fun y' => torusChart L (torusPi L z₀) ((torusPi L ∘ f) y') - k) =ᶠ[𝓝 y] f := by
      filter_upwards [hc (Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 4))] with y' hy'
      rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hy'
      rw [Function.comp_apply, (torus_chart_pi_near L hy').2, hk]
      abel
    have hch : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (torusChart L (torusPi L z₀)) (torusPi L z₀) := by
      have h := mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (mem_chart_source E (torusPi L z₀))
      rwa [torus_extChart] at h
    have hsub : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E => v - k)
        (torusChart L (torusPi L z₀) (torusPi L z₀)) :=
      ((differentiableAt_id.sub_const k).mdifferentiableAt)
    have hcomp : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E)
        (fun y' => torusChart L (torusPi L z₀) ((torusPi L ∘ f) y') - k) y :=
      hsub.comp y (hch.comp y hπ)
    exact hcomp.congr_of_eventuallyEq hev.symm
  rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hπn]
  rfl

/-- **`T(π ∘ (c + f)) = T f`** wherever `f` is continuous. -/
lemma t4nz_mfderiv (c : E) {f : X.S → E} {y : X.S} (hc : ContinuousAt f y) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => torusPi L (c + f z)) y =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f y := by
  have h1 := t4nz_mfderiv_pi L (f := fun z => c + f z) (y := y) (continuousAt_const.add hc)
  refine h1.trans ?_
  by_cases hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) f y
  · have h := mfderiv_add (mdifferentiableAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E)) (c := c)) hf
    rw [mfderiv_const] at h
    exact h.trans (zero_add _)
  have hcn : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => c + f z) y := by
    intro hcf
    apply hf
    have h := hcf.add (mdifferentiableAt_const (c := -c))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    change f z = (c + f z) + -c
    abel
  rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hcn]
  rfl

end Deriv

/-! ### 2. `∂̄_{J₀}` of the objects over `a = 0` -/

section Zero

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)

/-- **`∂̄_{J₀}(π ∘ (φ_q(q) + η)) = ½ (dη + J₀ ∘ dη ∘ j)`** on `twoSpheres`, for continuous `η`. -/
theorem t4nz_dbar_glued0 (q : TorusQ L) {η : twoSpheres.S → E} (hc : Continuous η) :
    twoSpheres.dbar (torusJ L J₀ hsq) (nodeQ_glued0 q η) = projF J₀ (dForm η) := by
  rw [torus4Node_glued0 L q η]
  funext y
  simp only [NodalSurface.dbar, NodalSurface.Tu, projF, twist, dForm, Pi.smul_apply,
    Pi.add_apply]
  rw [t4nz_mfderiv L (nodeQ_c q) hc.continuousAt]
  rfl

variable (om : SymplecticForm E (TorusQ L)) (q : TorusQ L)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "JN" => torus4NodeJ J₀ hsq
local notation "OQ" => saQCore q JN hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff

/-- `fGlue(0, η) = D η`, on the blocks. -/
lemma t4nz_fGlue_val (p : OQ) (hp : p.1.1 = 0) :
    (fGlue JN hsm G δ h0 hmono hA hδ hδ0 hG p.1).1 =
      linOpN twoSpheres_chartsOnto G δ h0 hmono J₀ p.1.2.1 := by
  have e : p.1 = (0, p.1.2) := Prod.ext hp rfl
  rw [e, fGlue_zero]
  exact linOpNL_zero JN G δ h0 hmono _

/-- **The zeros over `a = 0`**: for `p = (0, η)` in `O_q`, the glued map `Ψ(p) = π ∘ (φ_q(q) + η)`
on `twoSpheres` is `J₀`-holomorphic exactly when `fGlue(p) = D η = 0`. -/
theorem t4n_zeros_zero (p : OQ) (hp : p.1.1 = 0) :
    (saQObj om p).dbar (torusJ L J₀ hsq) = 0 ↔
      fGlue JN hsm G δ h0 hmono hA hδ hδ0 hG p.1 = 0 := by
  obtain ⟨hcs, hm, hr, hsob⟩ := saQEta_spec p
  set η := saQEta p
  have hηc : Continuous η := hsob.1
  have e : saQObj om p = nodeQHGlued0 3 om le_rfl q hsob hδ0 (hδ 0).le (saQ_small p)
      (saU_match hm) := by
    rw [saQObj, dif_pos hp]
  have key : ∀ α : StableMap om 4 3 (δ 0), α = nodeQHGlued0 3 om le_rfl q hsob hδ0 (hδ 0).le
      (saQ_small p) (saU_match hm) →
      (α.dbar (torusJ L J₀ hsq) = 0 ↔ projF J₀ (dForm η) = 0) := by
    rintro _ rfl
    exact Iff.of_eq (congrArg (· = 0) (t4nz_dbar_glued0 L hsq q hηc))
  rw [key _ e]
  have hrep := isFormRep_linOpN twoSpheres_chartsOnto hsm G hcs hr J₀
  have hval := t4nz_fGlue_val L hsq q hsm G δ h0 hmono hA hδ hδ0 hG p hp
  constructor
  · intro h0'
    rw [h0'] at hrep
    refine Subtype.ext ?_
    rw [hval]
    exact (IsFormRep.unique hrep isFormRep_zero)
  · intro hf
    have h0' : linOpN twoSpheres_chartsOnto G δ h0 hmono J₀ p.1.2.1 = 0 := by
      rw [← hval, hf]; rfl
    rw [h0'] at hrep
    obtain ⟨hconst, -⟩ := eq_const_of_isFormRep_zero JN hsm hcs hm hr hrep
    rw [hconst, dForm_const, projF_zero]

end Zero

end GWMemoir
