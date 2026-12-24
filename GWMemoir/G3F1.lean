import GWMemoir.G3B6

/-!
# The readings of the branches over the nodal sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2, for `g = 1`, `m = 1`,
`A = 0` and the target `E / Λ`.

* **`g3f_Pb_cont`**, `g3f_Pb_nonneg`, `g3f_Pb_pos`: the periodic bump function is continuous,
  nonnegative, and positive at the marked point.
* **`g3f_sg_smul`**: the reading of vectors of the fibres as forms on the domains is homogeneous.
* **`g3f_node_read`**: over `a = 0` in the node chart the values are forms on the nodal sphere with
  the reading `± ε Pb · e₀` in the coordinate `s + i t`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The bump function -/

section Bump

variable (N : G3Num)

/-- **The periodic bump function is continuous.** -/
theorem g3f_Pb_cont : Continuous (g3b_Pb N) := by
  refine continuous_iff_continuousAt.2 fun ζ₀ => ?_
  -- near `ζ₀` it is `kap_τ ∘ π_τ` for a large real `τ`
  set r : ℝ := N.h₀ + 2 * |ζ₀.re| + 2 with hr
  have hp : 0 < r := by have := N.h₀_pos; positivity
  let τ : G1ybSh := ⟨(r : ℂ), by rwa [Complex.ofReal_re]⟩
  have hτr : τ.1.re = r := Complex.ofReal_re r
  have hc : Continuous fun ζ : ℂ => N.kap τ (g1yb_pi τ ζ) := by
    obtain ⟨K, hK, h⟩ := g3b_kapF_smooth N
    have e : (fun ζ : ℂ => N.kap τ (g1yb_pi τ ζ)) = fun ζ => K (τ.1, g3b_uv τ.1 (ζ.re, ζ.im)) :=
      funext fun ζ => (g3b_kapF_sh N τ _).symm.trans (h τ.1 τ.2 _)
    rw [e]
    refine hK.continuousOn.comp_continuous ?_ fun ζ => τ.2
    unfold g3b_uv
    fun_prop
  refine hc.continuousAt.congr ?_
  have hO : IsOpen {ζ : ℂ | |ζ.re| < r / 2} :=
    isOpen_lt (Complex.continuous_re.abs) continuous_const
  have h0 : ζ₀ ∈ {ζ : ℂ | |ζ.re| < r / 2} := by
    change |ζ₀.re| < r / 2
    have := N.h₀_pos
    rw [hr]; linarith
  filter_upwards [hO.mem_nhds h0] with ζ hζ
  refine g3b_kap_pi N ?_ ?_
  · rw [hτr, hr]; linarith [abs_nonneg ζ₀.re]
  · rw [hτr]; exact (show |ζ.re| < r / 2 from hζ).le

lemma g3f_Pb_nonneg (ζ : ℂ) : 0 ≤ g3b_Pb N ζ := by
  set r : ℝ := N.h₀ + 2 * |ζ.re| with hr
  have hp : 0 < r := by have := N.h₀_pos; positivity
  let τ : G1ybSh := ⟨(r : ℂ), by rwa [Complex.ofReal_re]⟩
  have hτr : τ.1.re = r := Complex.ofReal_re r
  rw [← g3b_kap_pi N (τ := τ) (by rw [hτr, hr]; linarith [abs_nonneg ζ.re])
    (by rw [hτr, hr]; linarith [N.h₀_pos])]
  exact N.kap_nonneg τ _

lemma g3f_Pb_pos : 0 < g3b_Pb N 0 := by
  rw [g3b_Pb_of N (n := 0) (by simp)]
  simpa using g3b_bump_pos N

end Bump

/-! ## 2. The readings -/

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma g3f_ofVal_smul (J₀ : E →L[ℝ] E) {m : ℕ} (X : NodalSurface m) (r : ℝ) (w : X.S → E) :
    g2d_ofVal J₀ X (r • w) = r • g2d_ofVal J₀ X w := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  change _ = r • g2d_ofVal J₀ X w y v
  rw [g2d_ofVal_apply, g2d_ofVal_apply, Pi.smul_apply, map_smul]

lemma g3f_pull_smul {X Y : NodalSurface 1} (u : X.Iso Y) (r : ℝ) (θ : Form E Y) :
    u.pullbackForm (r • θ) = r • u.pullbackForm θ :=
  funext fun _ => ContinuousLinearMap.smul_comp _ _ _

variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)
  {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))
  (N : G3Num) (e₀ : E)

local notation "CH" => g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl
local notation "CF" => g2dFam L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl
local notation "NA" => g1ydNa L S j hD hF hδ0 hβ
local notation "VF" => g3bVal L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀

/-- **The reading of vectors as forms is homogeneous.** -/
theorem g3f_sg_smul : ∀ (i : Option ι) (q : ((CH) i).O) (r : ℝ) (v : ((CF) i).data.rep.L q)
    {X : NodalSurface 1} {θ : Form E X}, ((CF) i).sg q v.1.down = ⟨X, θ⟩ →
      ((CF) i).sg q (r • v).1.down = ⟨X, r • θ⟩
  | none => fun (z : G1ydNO L S j hD hF hδ0 hβ) r v X θ h => by
      have ha := g3b_na_half L S j hD hF hδ0 hβ z
      change g2dNs J J₀ β (NA z) ha (g1za_f J F hS hF v.1.down) = _ at h
      change g2dNs J J₀ β (NA z) ha (g1za_f J F hS hF (r • v.1.down)) = _
      have e : g1za_f J F hS hF (r • v.1.down) = r • g1za_f J F hS hF v.1.down :=
        (g1za_fL J F hS hF).map_smul r _
      rw [e]
      by_cases hz : NA z = 0
      · rw [g2dNs_zero J J₀ β ha hz] at h ⊢
        cases h
        have hv := g2d_f_vals J F hS hF v.1.down
        have h1 := gwIsoCmp_form_read J (Submodule.smul_mem _ r (gwIsoCmp_form_mem J
          (g1za_f J F hS hF v.1.down)))
        rw [gwIsoCmp_read_smul, gwIsoCmp_read_form J hv] at h1
        exact congrArg (Sigma.mk _) h1
      · rw [g2dNs_ne J J₀ β ha hz] at h ⊢
        cases h
        refine congrArg (Sigma.mk _) (Eq.trans (congrArg _ ?_) (g3f_ofVal_smul J₀ _ r _))
        funext x
        have h1 := congrFun (g2d_H_smul J F hS hF (β := β) hz ha r v.1.down) (g1ya_e hz ha x)
        have h2 : (g1ya_e hz ha).symm (g1ya_e hz ha x) = x := (g1ya_e hz ha).symm_apply_apply x
        rw [← e]
        refine (congrArg (gwIsoG_u β (NA z) (g1za_f J F hS hF (r • v.1.down))) h2).symm.trans
          (h1.trans ?_)
        exact congrArg (fun y => r • gwIsoG_u β (NA z) (g1za_f J F hS hF v.1.down) y) h2
  | some i => fun (z : (g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1).OD (D i)) r v X θ h => by
      have hc := gwIsoKP_a1_half hF hc1
      change g2dTs J₀ _ _ (g1za_H J F hS hF β hc0 hc v.1.down) = _ at h
      change g2dTs J₀ _ _ (g1za_H J F hS hF β hc0 hc (r • v.1.down)) = _
      have h1 := g2d_H_smul J F (h0 := h0) (hmono := hmono) hS hF (β := β) hc0 hc r v.1.down
      refine (congrArg (g2dTs J₀ _ _) h1).trans ?_
      cases h
      refine congrArg (Sigma.mk _) (Eq.trans (congrArg _ ?_) (g3f_ofVal_smul J₀ _ r _))
      funext x
      exact map_smul _ _ _

/-- **Over `a = 0` the values have the reading `± ε Pb · e₀`** in the coordinate `s + i t` of
`S² \ {±e₂}`. -/
theorem g3f_node_read (z : G1ydNO L S j hD hF hδ0 hβ) (h : NA z = 0) (l : Fin 24) :
    ∃ θ : Form E sphereNode, ((CF) none).sg z ((VF) none z l).1.down = ⟨sphereNode, θ⟩ ∧
      ∀ x : ℝ × ℝ, gwIsoCmp_read θ (gwIsoCmp_P x) = g3b_Pb N ⟨x.1, x.2⟩ • g3bSg N l • e₀ := by
  have ha := g3b_na_half L S j hD hF hδ0 hβ z
  refine ⟨gwIsoCmp_form J (g1za_f J F hS hF (g3bNodeVec J F hS hF hβ N J₀ e₀ (NA z) ha l)),
    g2dNs_zero J J₀ β ha h _, fun x => ?_⟩
  rw [gwIsoCmp_read_form J (g2d_f_vals J F hS hF _), g3bNodeVec_zero J F hS hF hβ N J₀ e₀ ha h]
  have e : g1za_f J F hS hF (g3bSg N l • g3bX0 J F (h0 := h0) (hmono := hmono) hS hF hβ N e₀) =
      g3bSg N l • g1za_f J F hS hF (g3bX0 J F hS hF hβ N e₀) :=
    (g1za_fL J F hS hF).map_smul _ _
  have h1 := g3bX0_read J F (h0 := h0) (hmono := hmono) hS hF hβ N e₀ ⟨x.1, x.2⟩
  rw [gwIsoCmp_F_eq] at h1
  rw [e, Pi.smul_apply, h1, smul_comm]

end Read

end GWMemoir
