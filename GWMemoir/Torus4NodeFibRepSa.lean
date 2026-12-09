import GWMemoir.Torus4NodeFibRepZero
import GWMemoir.SaFibInFill

/-!
# Holomorphic glued maps on `S_a`, `a ≠ 0`, are zeros of the filled section (torus)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, p. 13), Theorem 2.49 (p. 50), Proposition 3.12 (p. 69) and (4.4)–(4.6) (pp. 103–104), on
the flat torus `Q = T^{2n} = E / Λ` with `J = J₀` constant.

For `p = (a, η)` in `O_q` with `a ≠ 0`, the object `Ψ(p)` is `π ∘ f` on `S_a = (S², j)`
(`nodeSa_surf`), `f = nodeSec_u a (φ_q(q)) η` the glued map into `E` (`torus4Node_gluedSa`).

* `t4ns_dbar_sa`: `∂̄_{J₀}(π ∘ f) = ½ (df + J₀ ∘ df ∘ j)` on `S_a`.
* `t4ns_glued_const`: the glued map of a constant section is constant.
* `t4ns_fGlue_cst`: `fGlue(a, e) = 0` for the constant sections, every `a`.
* `t4ns_saK_cst`: the constant sections lie in the splicing core over `a`, `0 < |a| < a₂`
  (`mem_saO_of_rho`: `ρ_a fGlue = fGlue` there).
* **`t4n_zeros_sa_of_dbar`**: if `Ψ(p)` is `J₀`-holomorphic, then `f` is constant (Liouville on
  `S²`, `f` being `C¹`, `areaH_contMDiff_u`), so `η` is constant (Proposition 3.12 on the
  fibre `a`, `saU_eta_eq`), and `fGlue(p) = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold
open Neck (isCutoff_stdCutoff stdCutoff)

/-! ### 1. Constant sections -/

section Const

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The glued map of a constant section is constant**: `⊕_a(c + x) = c + x`. -/
lemma t4ns_glued_const (β : ℝ → ℝ) (a : ℂ) (c x : E) :
    nodeU_glued (Equiv.refl E) c nodeU_stdDisks β a (fun _ : twoSpheres.S => x) =
      fun _ => c + x := by
  funext z
  rcases z with z | z
  · rfl
  · rw [memoir_glued_neck_node]
    simp only [Neck.glue, Neck.extP, Neck.extN, nodeU_pair, Function.comp_def, nodeU_exp,
      Equiv.refl_apply, Equiv.refl_symm]
    rw [← add_smul, add_sub_cancel, one_smul]

end Const

section Filled

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

/-- **`fGlue(a, e) = 0` for the constant sections**, every `a` (`filledOp_isScFredholm`,
`crScN_cstScN`). -/
lemma t4ns_fGlue_cst (a : ℂ) (e : E) :
    fGlue J hsm G δ h0 hmono hA hδ hδ0 hG (a, cstScN J hsm G δ h0 hmono hA hδ hδ0 hG e) = 0 := by
  rw [fGlue, linFamMap]
  by_cases h : GlueSmall hG a
  · rw [glueFam_of J hsm G δ h0 hmono hA hδ hδ0 hG h]
    exact (filledOp_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2).2.2.2 e
  · rw [glueFam_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h]
    exact crScN_cstScN J hsm G δ h0 hmono hA hδ hδ0 hG e

/-- **The constant sections lie in the splicing core over `a`**, `0 < |a| < a₂`. -/
lemma t4ns_saK_cst {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < saA2 hG) (e : E) :
    SaK A δ h0 hmono isCutoff_stdCutoff a (cstScN J hsm G δ h0 hmono hA hδ hδ0 hG e).1 := by
  have hO := mem_saO_of_rho J hsm G δ h0 hmono hA hδ hδ0 hG
    (a, cstScN J hsm G δ h0 hmono hA hδ hδ0 hG e) ha (by
      rw [t4ns_fGlue_cst]
      exact map_zero _)
  have hP := ((mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG _).1 hO).2
  exact (saProj_eq_self_iff_saK J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff ha0
    (ha.trans_le (saA2_le_a1 hG)) _).1 hP

end Filled

/-! ### 2. `∂̄_{J₀}` on `S_a` and the zeros -/

section Sa

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)

/-- `∂̄_{J₀}(π ∘ f) = ½ (df + J₀ ∘ df ∘ j)` for continuous `f : S → E`, on any surface. -/
theorem t4ns_dbar_pi {m : ℕ} (X : NodalSurface m) {f : X.S → E} (hc : Continuous f) :
    X.dbar (torusJ L J₀ hsq) (torusPi L ∘ f) = projF J₀ (dForm f) := by
  funext y
  simp only [NodalSurface.dbar, NodalSurface.Tu, projF, twist, dForm, Pi.smul_apply,
    Pi.add_apply]
  rw [t4nz_mfderiv_pi L hc.continuousAt]
  rfl

/-- **`∂̄_{J₀}(π ∘ f) = ½ (df + J₀ ∘ df ∘ j)` on `S_a`**, `f = nodeSec_u a (φ_q(q)) η`. -/
theorem t4ns_dbar_sa (q : TorusQ L) {β : ℝ → ℝ} {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    {η : twoSpheres.S → E} (hc : Continuous (nodeSec_u β a (nodeQ_c q) η)) :
    (nodeSa_surf a ha0 ha).dbar (torusJ L J₀ hsq) (nodeQ_u q β a η) =
      projF J₀ (dForm (X := nodeSa_surf a ha0 ha) (nodeSec_u β a (nodeQ_c q) η)) := by
  rw [show nodeQ_u q β a η = torusPi L ∘ nodeSec_u β a (nodeQ_c q) η from
    torus4Node_gluedSa L q β a η]
  exact t4ns_dbar_pi L hsq (nodeSa_surf a ha0 ha) (f := nodeSec_u β a (nodeQ_c q) η) hc

variable (om : SymplecticForm E (TorusQ L)) (q : TorusQ L)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "JN" => torus4NodeJ J₀ hsq
local notation "OQ" => saQCore q JN hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff

/-- **A `J₀`-holomorphic glued map on `S_a`, `a ≠ 0`, is a zero of the filled section**: its
lift `f` to `E` is constant (Liouville on `S²`), so `η` is constant (Proposition 3.12 on the
fibre `a`), and `fGlue(a, η) = 0`. -/
theorem t4n_zeros_sa_of_dbar (h1 : ∀ j, A.s0 j = 1) (p : OQ) (hp : p.1.1 ≠ 0)
    (hd : (saQObj om p).dbar (torusJ L J₀ hsq) = 0) :
    fGlue JN hsm G δ h0 hmono hA hδ hδ0 hG p.1 = 0 := by
  obtain ⟨hcs, hm, hr, hsob⟩ := saQEta_spec p
  set η := saQEta p
  have ha := saQCore_half p
  obtain ⟨hPsi, -, hfc, -⟩ :=
    (memoir_glued_regular_node_sob isCutoff_stdCutoff (nodeQ_c q) hsob).2 p.1.1 hp ha
  set f := nodeSec_u stdCutoff p.1.1 (nodeQ_c q) η
  have e : saQObj om p = nodeQHGluedSa 3 om isCutoff_stdCutoff le_rfl q hsob (saQ_small p)
      p.1.1 hp ha := by
    rw [saQObj, dif_neg hp]
  have key : ∀ α : StableMap om 4 3 (δ 0), α = nodeQHGluedSa 3 om isCutoff_stdCutoff le_rfl q
      hsob (saQ_small p) p.1.1 hp ha → α.dbar (torusJ L J₀ hsq) = 0 →
        projF J₀ (dForm (X := nodeSa_surf p.1.1 hp ha) f) = 0 := by
    rintro _ rfl h
    rw [← t4ns_dbar_sa L hsq q hp ha hfc]
    exact h
  have hf0 := key _ e hd
  -- `f` is `J₀`-holomorphic, hence constant
  have hC1 := areaH_contMDiff_u isCutoff_stdCutoff le_rfl hp ha (nodeQ_c q) hsob
  have hJ : ∀ w, J₀ (J₀ w) = -w := fun w => by
    have := congrArg (fun T : E →L[ℝ] E => T w) hsq
    simpa using this
  have hh : ∀ y, y ≠ pt 2 → ∀ w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f y (jStdMap y w) =
      J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f y w) := by
    intro y _ w
    have h := congrArg (fun ξ : Form E (nodeSa_surf p.1.1 hp ha) => ξ y w) hf0
    set D : E2 →L[ℝ] E := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f y with hD
    have h' : (1 / 2 : ℝ) • (D w + J₀ (D (jStdMap y w))) = 0 := h
    have h2 : D w + J₀ (D (jStdMap y w)) = 0 := by
      rcases smul_eq_zero.1 h' with h'' | h''
      · norm_num at h''
      · exact h''
    have h3 := congrArg J₀ h2
    rw [map_add, hJ, map_zero] at h3
    rw [add_comm] at h3
    exact neg_add_eq_zero.1 h3
  have hconst : ∀ y, f y = f (pt 2) := eq_const_of_holo_off_pt2 hfc
    (fun y _ => (hC1 y).mdifferentiableAt one_ne_zero) J₀ hJ hh
  -- the section is the constant `e' = f(e₂) - φ_q(q)`
  set e' := f (pt 2) - nodeQ_c q
  have hglue : nodeU_glued (Equiv.refl E) (nodeQ_c q) nodeU_stdDisks stdCutoff p.1.1 η =
      nodeU_glued (Equiv.refl E) (nodeQ_c q) nodeU_stdDisks stdCutoff p.1.1
        (fun _ => e') := by
    rw [t4ns_glued_const]
    funext z
    rw [← hPsi z, hconst]
    change f (pt 2) = nodeQ_c q + (f (pt 2) - nodeQ_c q)
    abel
  have hK := saUCore_saK (saQToU p) hp
  have ha2 : ‖p.1.1‖ < saA2 hG := (t4nb_saA2_eq hG).symm ▸ p.2.1.1
  have hK' := t4ns_saK_cst JN hsm G δ h0 hmono hA hδ hδ0 hG hp ha2 e'
  have hr' : IsRep (fun _ : twoSpheres.S => e')
      (cstScN JN hsm G δ h0 hmono hA hδ hδ0 hG e').1 := isRep_constBlocks A e'
  have hη : η = fun _ => e' := saU_eta_eq isCutoff_stdCutoff hA h1 hp ha hK hK' hsob.1
    continuous_const hm (fun _ _ _ => rfl) hr hr' hglue
  have hv : p.1.2 = cstScN JN hsm G δ h0 hmono hA hδ hδ0 hG e' :=
    Subtype.ext (IsRep.unique' (hη ▸ hr) hr')
  have hp1 : p.1 = (p.1.1, cstScN JN hsm G δ h0 hmono hA hδ hδ0 hG e') := Prod.ext rfl hv
  rw [hp1]
  exact t4ns_fGlue_cst JN hsm G δ h0 hmono hA hδ hδ0 hG _ e'

end Sa

end GWMemoir
