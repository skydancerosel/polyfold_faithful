import GWMemoir.GlueKScSmoothConj
import GWMemoir.GlueProp423

/-!
# `K_a` is continuous in `a ≠ 0` as an sc⁺-operator

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116).

By `glKP_conj`, `glKN_conj`, `K_a` depends on `a` only through shifts `τ_{(·)}`, which are jointly
continuous (`continuous_shH_joint`).  Hence `(R, ϑ, v) ↦ K_{R,ϑ} v` is continuous on every level
(`continuous_glKL`), and since `K_a` depends on the twist only modulo `1` (`glKL_int`), with a
continuous local lift of the twist near every `a₀ ≠ 0`:

* **`isSc0_glueKMap`**: `(a, η) ↦ K_a η` is sc⁰ from `{0 < |a| < a₀} ⊂ ℂ ⊕ E` into the shifted
  fibre `F¹`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff ENNReal Manifold

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir.Neck

lemma Continuous.shH_fun {X : Type*} [TopologicalSpace X] {k : ℕ} {d : ℝ} {hd : 0 ≤ d}
    {f g : X → ℝ} {u : X → H k hd} (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) :
    Continuous fun x => shH (f x) (g x) (u x) := by
  have h := (continuous_shH_joint (k := k) (hd := hd)).comp ((hf.prodMk hg).prodMk hu)
  exact h

end GWMemoir.Neck

namespace GWMemoir

open Neck (βa F3 F4 IsCutoff shH reflH mulHL trH kq glLength glTwist isCutoff_stdCutoff)

section Cont

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (jx jy : Fin A.nn) (n : ℕ) (k : Fin (Module.finrank ℝ E))

local notation "Prm" => (ℝ × ℝ) × (blocks A δ h0 hmono) n

lemma continuous_glSP : Continuous fun p : Prm => glSP δ h0 hmono p.1.1 jx n k p.2 :=
  Neck.Continuous.shH_fun (by fun_prop) continuous_const
    ((neckWL δ h0 hmono n (jx, k)).continuous.comp continuous_snd)

lemma continuous_glSN : Continuous fun p : Prm => glSN δ h0 hmono p.1.1 p.1.2 jy n k p.2 :=
  Neck.Continuous.shH_fun (by fun_prop) (by fun_prop)
    ((reflH 0 0).continuous.comp ((neckWL δ h0 hmono n (jy, k)).continuous.comp continuous_snd))

lemma continuous_glC0 : Continuous fun p : Prm => glC0 δ h0 hmono p.1.1 p.1.2 jx jy n k p.2 :=
  continuous_const.mul
    (((trH (Neck.hm3 n) 0).continuous.comp (continuous_glSP δ h0 hmono jx n k)).add
      ((trH (Neck.hm3 n) 0).continuous.comp (continuous_glSN δ h0 hmono jy n k)))

lemma continuous_glKP : Continuous fun p : Prm => glKP δ h0 hmono hβ p.1.1 p.1.2 jx jy n k p.2 := by
  have e : (fun p : Prm => glKP δ h0 hmono hβ p.1.1 p.1.2 jx jy n k p.2) = fun p =>
      shH (p.1.1 / 2) 0 (glMulW0 δ h0 hmono hβ n Neck.kG1 Neck.contDiff_kG1
        (glSP δ h0 hmono p.1.1 jx n k p.2)) +
      shH (p.1.1 / 2) 0 (glMulW0 δ h0 hmono hβ n Neck.kG2 Neck.contDiff_kG2
        (glSN δ h0 hmono p.1.1 p.1.2 jy n k p.2)) +
      glC0 δ h0 hmono p.1.1 p.1.2 jx jy n k p.2 •
        shH (p.1.1 / 2) 0 (glTestW0 δ h0 hmono hβ n F4 Neck.contDiff_F4) :=
    funext fun p => glKP_conj δ h0 hmono hβ _ _ jx jy n k p.2
  rw [e]
  refine ((Neck.Continuous.shH_fun (by fun_prop) continuous_const
    ((ContinuousLinearMap.continuous _).comp (continuous_glSP δ h0 hmono jx n k))).add
    (Neck.Continuous.shH_fun (by fun_prop) continuous_const
    ((ContinuousLinearMap.continuous _).comp (continuous_glSN δ h0 hmono jy n k)))).add
    ((continuous_glC0 δ h0 hmono jx jy n k).smul
      (Neck.Continuous.shH_fun (by fun_prop) continuous_const continuous_const))

lemma continuous_glKN : Continuous fun p : Prm => glKN δ h0 hmono hβ p.1.1 p.1.2 jx jy n k p.2 := by
  have e : (fun p : Prm => glKN δ h0 hmono hβ p.1.1 p.1.2 jx jy n k p.2) = fun p =>
      shH (p.1.1 / 2) 0 (glMulW0 δ h0 hmono hβ n Neck.kG4 Neck.contDiff_kG4
        (glSP δ h0 hmono p.1.1 jx n k p.2)) +
      shH (p.1.1 / 2) 0 (glMulW0 δ h0 hmono hβ n Neck.kG1 Neck.contDiff_kG1
        (glSN δ h0 hmono p.1.1 p.1.2 jy n k p.2)) +
      glC0 δ h0 hmono p.1.1 p.1.2 jx jy n k p.2 •
        shH (p.1.1 / 2) 0 (glTestW0 δ h0 hmono hβ n Neck.kG6 Neck.contDiff_kG6) :=
    funext fun p => glKN_conj δ h0 hmono hβ _ _ jx jy n k p.2
  rw [e]
  refine ((Neck.Continuous.shH_fun (by fun_prop) continuous_const
    ((ContinuousLinearMap.continuous _).comp (continuous_glSP δ h0 hmono jx n k))).add
    (Neck.Continuous.shH_fun (by fun_prop) continuous_const
    ((ContinuousLinearMap.continuous _).comp (continuous_glSN δ h0 hmono jy n k)))).add
    ((continuous_glC0 δ h0 hmono jx jy n k).smul
      (Neck.Continuous.shH_fun (by fun_prop) continuous_const continuous_const))

/-- **`(R, ϑ, v) ↦ K_{R,ϑ} v` is continuous on every level.** -/
theorem continuous_glKL :
    Continuous fun p : Prm => glKL δ h0 hmono hβ p.1.1 p.1.2 jx jy n p.2 := by
  refine continuous_const.prodMk (continuous_pi fun jk => ?_)
  change Continuous fun p : Prm => glKBlk δ h0 hmono hβ p.1.1 p.1.2 jx jy n jk p.2
  by_cases hx : jk.1 = jx
  · simp only [glKBlk, if_pos hx, ContinuousLinearMap.comp_apply]
    exact (ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
      (continuous_glKP δ h0 hmono hβ jx jy n jk.2))
  by_cases hy : jk.1 = jy
  · have e : (fun p : Prm => glKBlk δ h0 hmono hβ p.1.1 p.1.2 jx jy n jk p.2) = fun p =>
        -shH (p.1.1 + A.s0 jy) p.1.2 (reflH 0 0 (glCast δ h0 hmono n
          (glKN δ h0 hmono hβ p.1.1 p.1.2 jx jy n jk.2 p.2))) := funext fun p => by
      simp only [glKBlk, if_neg hx, if_pos hy, neg_apply, ContinuousLinearMap.comp_apply]
      rw [Neck.reflH_eq_shH (p.1.1 + A.s0 jy) p.1.2]
    rw [e]
    exact (Neck.Continuous.shH_fun (by fun_prop) (by fun_prop)
      ((ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
        (continuous_glKN δ h0 hmono hβ jx jy n jk.2)))).neg
  · simp only [glKBlk, if_neg hx, if_neg hy, zero_apply]
    exact continuous_const

end Cont

section B

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG

open scoped Classical in
/-- `a ↦ K_a` as a family of sc⁺-operators (`0` unless `0 < |a| < a₀`). -/
def gkPlusFam (a : ℂ) : ScOperator SE (SF).shift :=
  if h : GlueSmall hG a then glueK J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2
  else ScOperator.zeroOp SE (SF).shift

lemma isOpen_gkSmall : IsOpen {a : ℂ | GlueSmall hG a} :=
  isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)

/-- **`(a, η) ↦ K_a η ∈ F¹` is continuous on `{0 < |a| < a₀}` on every level.** -/
theorem famC_gkPlusFam :
    Neck.FamC {a : ℂ | GlueSmall hG a} (gkPlusFam J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  intro m
  rintro ⟨a₀, x₀⟩ ⟨ha₀, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨θ, hθk, hθ⟩ := Neck.exists_twist_lift_deriv ha₀.1
  have hθc : ContinuousAt θ a₀ := hθ.self_of_nhds.continuousAt
  refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
  have hev : ∀ᶠ p : ℂ × SE m in 𝓝 (a₀, x₀),
      (gkPlusFam J hsm G δ h0 hmono hA hδ hδ0 hG p.1 m p.2).1 =
        glKL δ h0 hmono isCutoff_stdCutoff (glLength p.1) (θ p.1) (glNodeX A) (glNodeY A) m
          p.2.1 := by
    filter_upwards [continuousAt_fst.eventually ((isOpen_gkSmall hG).mem_nhds ha₀)] with p hp
    obtain ⟨j, hj⟩ := hθk p.1 hp.1
    have e1 : (gkPlusFam J hsm G δ h0 hmono hA hδ hδ0 hG p.1 m p.2).1 =
        glKL δ h0 hmono isCutoff_stdCutoff (glLength p.1) (glTwist p.1) (glNodeX A) (glNodeY A) m
          p.2.1 := by
      rw [gkPlusFam, dif_pos hp]
      rfl
    rw [e1, hj, glKL_int]
  have hc : ContinuousAt (fun p : ℂ × SE m => (((glLength p.1, θ p.1), p.2.1) :
      (ℝ × ℝ) × (blocks A δ h0 hmono) m)) (a₀, x₀) :=
    (((Neck.continuousAt_glLength ha₀.1).comp continuousAt_fst).prodMk
      (hθc.comp continuousAt_fst)).prodMk (continuous_subtype_val.comp continuous_snd).continuousAt
  have hK := (continuous_glKL δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) m).continuousAt.comp hc
  exact hK.congr (hev.mono fun p hp => hp.symm)

/-- **Part (b) of `GlueKScSmooth`**: `(a, η) ↦ K_a η` is sc⁰ from `{0 < |a| < a₀}` into `F¹`. -/
theorem isSc0_glueKMap :
    IsSc0 (linFamDom SE) (SF).shift {p | GlueSmall hG p.1}
      (glueKMap J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  have h := Neck.isSc0_famMap (famC_gkPlusFam J hsm G δ h0 hmono hA hδ hδ0 hG)
  refine h.congr fun p _ => ?_
  simp only [Neck.famMap, gkPlusFam, glueKMap]
  split_ifs <;> rfl

end B

end GWMemoir
