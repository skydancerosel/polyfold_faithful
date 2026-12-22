import GWMemoir.P1BunT19
import GWMemoir.P1NCR
import GWMemoir.P1BunT10
import GWMemoir.NTBundleG3

/-!
# The fibre map from the node chart to the smooth chart, and the section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Lemma 3.17 (pp. 72–74), (4.2) (p. 102) and §4 (pp. 101–121): on forms, the fibre
part of the transition from the chart at `(id, e₂)` on `S² ∪ S²` to the smooth chart.

Let `η` be a section along `(id, e₂)`, `0 < |a| < 1/2`, `G` the glued map (`p1bu1G`), `N` a
holomorphic automorphism of the target and `ξ` a section along the identity with

  `N(G(Θ_a y)) = ex(y, ξ y)`  for every `y`   (`P1Bu1Base`),

all transports `Γ_N(ex(z, η z), z)`, `Γ(ex(y, ξ y), y)` being invertible.  With
`L(y) = Γ(ex(y, ξ y), y)⁻¹ dN(G(Θ_a y))`:

* **`p1bu1NA`**, **`p1bu1NB`**: `L · Θ_a^*(H F)` and `H'((Θ_a⁻¹)^*(L⁻¹ ϖ))`;
* **`p1bu1_NAB`**: `NA (NB ϖ) = ϖ`; **`p1bu1_NBA`**: `NB (NA F) = F - U Θ_a (Q F)`;
* **`p1bu1NA_J`**: `NA` commutes with the complex structures;
* **`p1bu1_H_dbar`**: if `F` is on the first sphere `Γ_N⁻¹ ∂̄(ex η)` where `χ ≠ 1` and the hat
  gluing of `Q F` is `½ (d + J₀ d j)(φ ∘ G)` where `χ = 1`, then `H F = ∂̄ G`;
* **`p1bu1NA_sec`**: for such `F`, `NA F = Γ⁻¹ ∂̄ (ex ξ)`, the section of the smooth chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff glLength)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The hypotheses on the base -/

/-- **The base data**: `N ∘ G ∘ Θ_a = ex(·, ξ)`, and the transports are invertible. -/
structure P1Bu1Base (a : ℂ) (s : Fin 3) (η : Section E2 twoSpheres) (N : HolAutS2)
    (ξ : Section E2 sphere3) : Prop where
  ha : a ∈ t4kΛ
  hU : ∀ z : S2, IsUnit (p1bu1M η z)
  hS : ∀ y : S2, IsUnit (ncM_localAddition.transport jStd (ncMU y) (ξ y))
  hex : ∀ y : S2, N.φ (p1bu1G a η (p1nsTh s a y)) = ncM_localAddition.ex ⟨ncMU y, ξ y⟩

variable {a : ℂ} {s : Fin 3} {η : Section E2 twoSpheres} {N : HolAutS2} {ξ : Section E2 sphere3}

/-- `dN(x) dN⁻¹(N x) = 1`. -/
lemma p1bu1_d_dψ (N : HolAutS2) (x : S2) (v : E2) :
    N.d x (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ x) v) = v := by
  have h := N.d_dψ (N.φ x) v
  rwa [N.left] at h

/-- `Θ_a` is holomorphic. -/
lemma p1bu1_holo_Th (s : Fin 3) (a : ℂ) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsTh s a) y).comp (jStdMap y) =
      (jStdMap (p1nsTh s a y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsTh s a) y) := by
  have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsTh s a) y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a).symm (p1nsMW s a y)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) y) :=
    mfderiv_comp y ((t4kM a).symm.contMDiff_toFun.mdifferentiableAt (by simp))
      ((p1nsMW s a).contMDiff_toFun.mdifferentiableAt (by simp))
  have h1 := zr_holo_symm (X := sphere3) (N := t4kM a) (p1bu1_holo_M a) (p1nsMW s a y)
  have h2 := p1bu1_holo_MW s a y
  rw [e]
  refine ContinuousLinearMap.ext fun v => ?_
  have h1' := congrArg (fun T : E2 →L[ℝ] E2 =>
    T (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) y v)) h1
  have h2' := congrArg (fun T : E2 →L[ℝ] E2 => T v) h2
  exact (congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a).symm (p1nsMW s a y)) h2').trans h1'

/-- `L(y) = Γ(ex(y, ξ y), y)⁻¹ dN(G(Θ_a y))`. -/
def p1bu1NL (a : ℂ) (s : Fin 3) (η : Section E2 twoSpheres) (N : HolAutS2)
    (ξ : Section E2 sphere3) (y : S2) : E2 →L[ℝ] E2 :=
  (Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))).comp
    (N.d (p1bu1G a η (p1nsTh s a y)))

/-- `L(y)⁻¹ = dN⁻¹ Γ(ex(y, ξ y), y)`. -/
def p1bu1NLi (a : ℂ) (s : Fin 3) (η : Section E2 twoSpheres) (N : HolAutS2)
    (ξ : Section E2 sphere3) (y : S2) : E2 →L[ℝ] E2 :=
  (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ (p1bu1G a η (p1nsTh s a y)))).comp
    (ncM_localAddition.transport jStd (ncMU y) (ξ y))

lemma p1bu1NL_Li (H : P1Bu1Base a s η N ξ) (y : S2) :
    (p1bu1NL a s η N ξ y).comp (p1bu1NLi a s η N ξ y) = ContinuousLinearMap.id ℝ E2 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := Ring.inverse_mul_cancel _ (H.hS y)
  change Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
    (N.d (p1bu1G a η (p1nsTh s a y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ
      (N.φ (p1bu1G a η (p1nsTh s a y))) (ncM_localAddition.transport jStd (ncMU y) (ξ y) v))) = v
  refine (congrArg _ (p1bu1_d_dψ N _ _)).trans ?_
  exact congrArg (fun T : E2 →L[ℝ] E2 => T v) h1

lemma p1bu1NLi_L (H : P1Bu1Base a s η N ξ) (y : S2) :
    (p1bu1NLi a s η N ξ y).comp (p1bu1NL a s η N ξ y) = ContinuousLinearMap.id ℝ E2 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := Ring.mul_inverse_cancel _ (H.hS y)
  have h2 : ncM_localAddition.transport jStd (ncMU y) (ξ y)
      (Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
        (N.d (p1bu1G a η (p1nsTh s a y)) v)) = N.d (p1bu1G a η (p1nsTh s a y)) v :=
    congrArg (fun T : E2 →L[ℝ] E2 => T (N.d (p1bu1G a η (p1nsTh s a y)) v)) h1
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ (p1bu1G a η (p1nsTh s a y)))
    (ncM_localAddition.transport jStd (ncMU y) (ξ y)
      (Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
        (N.d (p1bu1G a η (p1nsTh s a y)) v))) = v
  rw [h2]
  exact N.dψ_d _ v

/-- `L` intertwines `jStd` along `G ∘ Θ_a` and along the identity. -/
lemma p1bu1NL_J (H : P1Bu1Base a s η N ξ) (y : S2) :
    (p1bu1NL a s η N ξ y).comp (jStd.J (p1bu1G a η (p1nsTh s a y))) =
      (jStd.J (ncMU y)).comp (p1bu1NL a s η N ξ y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  change Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
      (N.d (p1bu1G a η (p1nsTh s a y)) (jStdMap (p1bu1G a η (p1nsTh s a y)) v)) =
    jStd.J (ncMU y) (Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
      (N.d (p1bu1G a η (p1nsTh s a y)) v))
  rw [p1bta_inv_comm jStd ξ y (H.hS y), ← H.hex y]
  congr 1
  exact (N.holo _ v).symm

/-! ## 2. The fibre maps -/

/-- **The fibre map from the node chart to the smooth chart**, on forms. -/
def p1bu1NA (H : P1Bu1Base a s η N ξ) (F : Form E2 twoSpheres) : Form E2 sphere3 :=
  p1bu1GA (p1bu1TrN H.ha η H.hU) s (p1bu1NL a s η N ξ) F

/-- **The inverse fibre map**, on forms. -/
def p1bu1NB (H : P1Bu1Base a s η N ξ) (ϖ : Form E2 sphere3) : Form E2 twoSpheres :=
  p1bu1GB (p1bu1TrN H.ha η H.hU) s (p1bu1NLi a s η N ξ) ϖ

/-- **`NA (NB ϖ) = ϖ`.** -/
theorem p1bu1_NAB (H : P1Bu1Base a s η N ξ) (ϖ : Form E2 sphere3) :
    p1bu1NA H (p1bu1NB H ϖ) = ϖ :=
  p1bu1_GAB _ s _ _ H.ha (p1bu1NL_Li H) ϖ

/-- **`NB (NA F) = F - U Θ_a (Q F)`.** -/
theorem p1bu1_NBA (H : P1Bu1Base a s η N ξ) (F : Form E2 twoSpheres) :
    p1bu1NB H (p1bu1NA H F) =
      F - (p1bu1TrN H.ha η H.hU).U (zyTheta a ((p1bu1TrN H.ha η H.hU).Q F)) :=
  p1bu1_GBA _ s _ _ H.ha (p1bu1NLi_L H) F

/-- **`NA` commutes with the complex structures.** -/
theorem p1bu1NA_J (H : P1Bu1Base a s η N ξ) (F : Form E2 twoSpheres) :
    p1bu1NA H (P1Bu1Tr.jN jStd.J p1ncJ0 F) =
      p1bu1Mz (fun y => jStd.J (ncMU y)) (p1bu1NA H F) :=
  p1bu1GA_J _ s _ (jT := fun z => jStd.J (p1bu1G a η z)) (p1bu1TrN_J H.ha η H.hU)
    (p1bu1NL_J H) F

/-! ## 3. The section -/

/-- `ex_{id}(η)` on the first sphere. -/
abbrev p1bu1W (η : Section E2 twoSpheres) : S2 → S2 := fun z => p1NLoc.ex ⟨z, η (Sum.inl z)⟩

/-- **The equations of the section at the node chart**: `F = Γ_N⁻¹ ∂̄(ex η)` on the first sphere
where `χ ≠ 1`, and the hat gluing of `Q F` is `½ (d + J₀ d j)(φ ∘ G)` where `χ = 1`. -/
structure P1Bu1Sec (ha : a ∈ t4kΛ) (hU : ∀ z : S2, IsUnit (p1bu1M η z))
    (F : Form E2 twoSpheres) : Prop where
  far : ∀ z : S2, p1bu1Chi z ≠ 1 → F (Sum.inl z) =
    (Ring.inverse (p1bu1M η z)).comp (sphere3.dbar jStd (p1bu1W η) z)
  near : ∀ z : S2, p1bu1Chi z = 1 → ∀ v, p1bu1Glu a ((p1bu1TrN ha η hU).Q F) z v =
    (1 / 2 : ℝ) • (dForm (X := sphere3) ((φp : S2 → E2) ∘ p1bu1G a η) z v +
      p1ncJ0 (dForm (X := sphere3) ((φp : S2 → E2) ∘ p1bu1G a η) z (jStdMap z v)))

/-- **`H F = ∂̄ G`** for the section `F` of the node chart. -/
theorem p1bu1_H_dbar (ha : a ∈ t4kΛ) (hU : ∀ z : S2, IsUnit (p1bu1M η z))
    (hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z)
    {F : Form E2 twoSpheres} (hF : P1Bu1Sec ha hU F) (z : S2) :
    (p1bu1TrN ha η hU).H F z = sphere3.dbar jStd (p1bu1G a η) z := by
  by_cases h : p1bu1Chi z = 1
  · have hz : 1 / 2 < p1nsHt z := by
      linarith [p1bu1Chi_ht (y := z) (by rw [h]; exact one_ne_zero)]
    refine ((p1bu1TrN ha η hU).H_of_eq h F).trans ?_
    have ho : ∀ᶠ y : S2 in 𝓝 z, 1 / 2 < p1nsHt y :=
      contMDiff_p1nsHt.continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds hz)
    have hev : p1bu1G a η =ᶠ[𝓝 z] (φp).symm ∘ ((φp : S2 → E2) ∘ p1bu1G a η) :=
      ho.mono fun y hy => ((φp).left_inv (p1bu1G_source η hy.le)).symm
    have hs := p1bu1G_source (a := a) η hz.le
    have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((φp : S2 → E2) ∘ p1bu1G a η) z :=
      (s2_mdifferentiableAt_chart _ _ hs).comp z (hG z)
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := nt_dbar_chart (X := sphere3) hev hd v
    have h2 := hF.near z h v
    refine (congrArg (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bu1G a η z) (p1bu1G a η z))
      (h2.trans h1.symm)).trans ?_
    exact s2_tcc_inv _ _ hs _
  · refine ((p1bu1TrN ha η hU).H_of_ne h F).trans ?_
    have ho : ∀ᶠ y : S2 in 𝓝 z, p1nsHt y < 43 / 50 :=
      contMDiff_p1nsHt.continuous.continuousAt.eventually
        (isOpen_Iio.mem_nhds (p1bu1Chi_ht' h))
    have hev : p1bu1G a η =ᶠ[𝓝 z] p1bu1W η :=
      ho.mono fun y hy => p1bu1_gl_far isCutoff_stdCutoff ha _ hy.le
    rw [hF.far z h, g3_dbar_congr hev]
    exact ContinuousLinearMap.ext fun v =>
      congrArg (fun T : E2 →L[ℝ] E2 => T (sphere3.dbar jStd (p1bu1W η) z v))
        (Ring.mul_inverse_cancel _ (hU z))

/-- **The section is transported to the section**: `NA F = Γ⁻¹ ∂̄(ex ξ)`. -/
theorem p1bu1NA_sec (H : P1Bu1Base a s η N ξ)
    (hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z)
    {F : Form E2 twoSpheres} (hF : P1Bu1Sec H.ha H.hU F) :
    p1bu1NA H F = s2Fu jStd ncMU ξ := by
  refine funext fun y : S2 => ?_
  have e : (fun x : S2 => ncM_localAddition.ex ⟨ncMU x, ξ x⟩) =
      N.φ ∘ (p1bu1G a η ∘ p1nsTh s a) := funext fun x => (H.hex x).symm
  have h1 : sphere3.dbar jStd (p1bu1G a η ∘ p1nsTh s a) y =
      (sphere3.dbar jStd (p1bu1G a η) (p1nsTh s a y)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsTh s a) y) :=
    nb_dbar_comp_holo (p1nsTh s a) (p1bu1_holo_Th s a) rfl (hG _)
  have h2 : sphere3.dbar jStd (fun x : S2 => ncM_localAddition.ex ⟨ncMU x, ξ x⟩) y =
      (N.d (p1bu1G a η (p1nsTh s a y))).comp
        ((sphere3.dbar jStd (p1bu1G a η) (p1nsTh s a y)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsTh s a) y)) := by
    rw [e, ← h1]
    exact p1nc_dbar_aut (X := sphere3) N _ y
  change (p1bu1NL a s η N ξ y).comp (((p1bu1TrN H.ha η H.hU).H F (p1nsTh s a y)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsTh s a) y)) =
    (Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))).comp
      (sphere3.dbar jStd (fun x : S2 => ncM_localAddition.ex ⟨ncMU x, ξ x⟩) y)
  rw [h2, p1bu1_H_dbar H.ha H.hU hG hF]
  rfl

end GWMemoir
