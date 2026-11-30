import GWMemoir.GwIsoMixD
import GWMemoir.SaQSup

/-!
# The inverse of the splicing isomorphism is bounded on level `0`, and so is `v ↦ w(a, v)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism `⊕_a : K_a → H³(S_a)`, pp. 45–47) and Theorem 3.13 (pp. 69–70), at the self-node of
`sphereNode` (`GWMemoir.GwIsoIsoCore`, `GWMemoir.GwIsoMixD`).

The space of locally `H³` maps `S_a → E` (`gwIsoIC_H3`) carries no norm in the library.  We
measure a map `f` on `S_a` by the quotient norm `inf {‖v‖ : ⊕_a η_v = f}` of `H^{3,δ₀}_c`: the
bound below says that `(⊕_a)⁻¹ f` is bounded by a constant times the norm of every `v` with
`⊕_a η_v = f`.  It is the closed graph theorem: the level `0` of `H^{3,δ₀}_c` is complete, the
core fibre is closed, and the values of `⊕_a η_v` depend continuously on `v`, by the Sobolev
embedding `‖η_v(y)‖ ≤ K ‖v‖` (`gwIsoMix_eta_bound`).

* **`gwIsoMix_eta_bound`**: `‖η_v(y)‖ ≤ K ‖v‖` for every `y ∈ S²`, `K = saQK E`.
* `gwIsoMix_evalCLM`, `gwIsoMix_continuous_glued`: `v ↦ η_v(y)` and `v ↦ (⊕_a η_v)(x)` are
  continuous on level `0`.
* **`gwIsoMix_inv_bound`**: for `0 < |a| < a₁` there is `C` with
  `‖(⊕_a)⁻¹ (⊕_a η_v)‖ ≤ C ‖v‖` for every `v ∈ H^{3,δ₀}_c` (`gwIsoMix_invCLM`: the map
  `v ↦ (⊕_a)⁻¹ (⊕_a η_v)` is a bounded linear operator on level `0`).
* **`gwIsoMix_wCLM`**, **`gwIsoMix_w_continuous`**, **`gwIsoMix_w_bound`**: for every `a ∈ W`,
  `v ↦ w(a, v)` is a bounded linear operator on level `0` with values in `K_{a₀}`; it is the
  identity on `K_{a₀}` for `a = a₀` (`gwIsoMix_w_self`).
* **`gwIsoMix_thm313_partial`**: the transition set `M(Ψ, Ψ')` over `W` is the union of the
  graphs of `(a, v) ↦ (τ̃(a) - τ₀, w(a, v))` and of `R` of it on the open set `W × H^{3,δ₀}_c`,
  with first component sc-smooth and second component, for each `a ∈ W`, bounded linear on
  level `0`.
* `gwIsoMix_witness`: all hypotheses hold for an atlas, weights, a neck, a cut-off and `a₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The sup bound at the constant map on the nodal sphere -/

section Sup

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- Every coordinate of `η(y)` is bounded by `4 ‖v‖`. -/
theorem gwIsoMix_crd_bound {η : Section E sphereNode}
    (hc : IsContSection (fun _ => (0 : E)) η) {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (y : sphereNode.S) (k : Fin (Module.finrank ℝ E)) : |crd k (η y)| ≤ 4 * ‖v‖ := by
  have hv := norm_nonneg v
  have hself : ∀ w : E, tangentCoordChange 𝓘(ℝ, E) (0 : E) 0 0 w = w := fun w =>
    tangentCoordChange_self (mem_extChartAt_source (0 : E))
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · have h1 := abs_le_of_ae_eq_three (discBlock v i k) isOpen_discD discD_sub
      (continuousOn_discRep A continuous_const hc i k) (hr.1 i k) p (mem_discD_of_core hp)
    have e : discRep A i k η p = crd k (η (sphereNode.discPt (A.center i) (A.ε i) p)) := by
      simp only [discRep, discCut_eq_one hp, one_mul, hself]
    rw [e] at h1
    have h2 : ‖discBlock v i k‖ ≤ ‖v‖ := (norm_le_pi_norm (v.1) (i, k)).trans (norm_fst_le v)
    linarith
  · have e : crd k (η (A.node j)) = (neckBlock v j k).1 := ((hr.2 j k).1).symm
    rw [e]
    have h2 : ‖neckBlock v j k‖ ≤ ‖v‖ := (norm_le_pi_norm (v.2) (j, k)).trans (norm_snd_le v)
    have h3 : |(neckBlock v j k).1| ≤ ‖neckBlock v j k‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le _
    linarith
  · have hp1 : (0 : ℝ) < p.1 - A.s0 j := by linarith
    have hp' : (1 : ℝ) ≤ p.1 - A.s0 j := by linarith
    have h1 := abs_le_of_ae_eq_half (neckBlock v j k).2
      (continuousOn_neckRep A continuous_const hc j k) (fun s t => neckRep_add_one A j k η s t)
      ((hr.2 j k).2) (p := (p.1 - A.s0 j, p.2)) hp1
    have e : neckRep A j k η (p.1 - A.s0 j, p.2) =
        crd k (η (sphereNode.polar (A.hol j) p)) - (neckBlock v j k).1 := by
      rw [(hr.2 j k).1]
      simp only [neckRep, Real.smoothTransition.one_of_one_le hp', one_mul, sub_add_cancel,
        Prod.mk.eta, hself]
    rw [e] at h1
    have h2 : ‖neckBlock v j k‖ ≤ ‖v‖ := (norm_le_pi_norm (v.2) (j, k)).trans (norm_snd_le v)
    have h3 : |(neckBlock v j k).1| ≤ ‖neckBlock v j k‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le _
    have h4 : ‖(neckBlock v j k).2‖ ≤ ‖neckBlock v j k‖ := norm_snd_le _
    have h5 := abs_sub_abs_le_abs_sub (crd k (η (sphereNode.polar (A.hol j) p)))
      (neckBlock v j k).1
    linarith

/-- **The sup bound on the nodal sphere**: `‖η(y)‖ ≤ K ‖v‖`. -/
theorem gwIsoMix_sup_bound {η : Section E sphereNode}
    (hc : IsContSection (fun _ => (0 : E)) η) {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (y : sphereNode.S) : ‖η y‖ ≤ saQK E * ‖v‖ := by
  refine (ncLoc_norm_le_crd _).trans ?_
  rw [saQK, mul_comm 4, mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_comm (‖Module.finBasis ℝ E k‖)]
  exact mul_le_mul_of_nonneg_right (gwIsoMix_crd_bound hc hr y k) (norm_nonneg _)

end Sup

/-! ## 2. Continuity of the values in `v` -/

section Eval

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : SectionsDense A δ h0 hmono)

local notation "SE" => sectionSc A δ h0 hmono hD

/-- **`‖η_v(y)‖ ≤ K ‖v‖`** for every `v ∈ H^{3,δ₀}_c` and `y ∈ S²`. -/
theorem gwIsoMix_eta_bound (v : SE 0) (y : S2) : ‖gwIsoU_eta hD v y‖ ≤ saQK E * ‖v‖ :=
  gwIsoMix_sup_bound (gwIsoU_eta_spec hD v).1 (gwIsoU_eta_spec hD v).2.2 y

/-- **`v ↦ η_v(y)`** as a bounded linear map on level `0`. -/
def gwIsoMix_evalCLM (y : S2) : SE 0 →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun v => gwIsoU_eta hD v y
      map_add' := fun v v' => congrFun (gwIsoIC_eta_add hD v v') y
      map_smul' := fun c v => congrFun (gwIsoIC_eta_smul hD c v) y }
    (saQK E) (gwIsoMix_eta_bound hD · y)

lemma gwIsoMix_evalCLM_apply (y : S2) (v : SE 0) :
    gwIsoMix_evalCLM hD y v = gwIsoU_eta hD v y := rfl

/-- **`v ↦ (⊕_a η_v)(x)` is continuous on level `0`.** -/
theorem gwIsoMix_continuous_glued (β : ℝ → ℝ) (a : ℂ) (x : gwIsoT_Sa a) :
    Continuous fun v : SE 0 => gwIsoG_u β a (gwIsoU_eta hD v) x := by
  have hc : ∀ y, Continuous fun v : SE 0 => gwIsoU_eta hD v y := fun y =>
    (gwIsoMix_evalCLM hD y).continuous
  rcases x with p | z
  · exact hc p.1
  · have e : (fun v : SE 0 => gwIsoG_u β a (gwIsoU_eta hD v) (Sum.inr z : gwIsoT_Sa a)) =
        fun v : SE 0 =>
          β (z.1.1 - glLength a / 2) • gwIsoU_eta hD v (nodeU_chart.symm (nodeU_ep (z.1.1, z.2))) +
          (1 - β (z.1.1 - glLength a / 2)) • gwIsoU_eta hD v
            (sig.symm (nodeU_ep (glLength a - z.1.1, (glTwist a : S1) - z.2))) :=
      funext fun v => gwIsoG_u_cyl z
    rw [e]
    exact (continuous_const.smul (hc _)).add (continuous_const.smul (hc _))

end Eval

/-! ## 3. The inverse of the splicing isomorphism is bounded -/

section Inv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}
  (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1

/-- **`v ↦ ⊕_a η_v`** on all of level `0`, into the locally `H³` maps on `S_a`. -/
def gwIsoMix_glueLin : SE 0 →ₗ[ℝ] gwIsoIC_H3 E (gwIsoT_surf ha0 (ha)).S where
  toFun x := ⟨fun y => gwIsoG_u β a (gwIsoU_eta hD x) y,
    gwIsoG_sobInvHloc ha0 (ha) hβ (gwIsoG_sec_eta hD hS x)⟩
  map_add' x y := Subtype.ext ((congrArg (gwIsoG_u β a) (gwIsoIC_eta_add hD x y)).trans
    (gwIsoIC_u_add (gwIsoU_eta hD x) (gwIsoU_eta hD y)))
  map_smul' c x := Subtype.ext ((congrArg (gwIsoG_u β a) (gwIsoIC_eta_smul hD c x)).trans
    (gwIsoIC_u_smul c (gwIsoU_eta hD x)))

/-- **`v ↦ (⊕_a)⁻¹ (⊕_a η_v)`**, a linear map on level `0`. -/
def gwIsoMix_invLin : SE 0 →ₗ[ℝ] SE 0 :=
  (gwIsoIC_fib S j hD hF hβ (a := a)).subtype ∘ₗ
    ((gwIsoIC_equiv S j hD hS hF hδ0 hβ ha0 ha1).symm.toLinearMap ∘ₗ
      gwIsoMix_glueLin hD hS hF hβ ha0 ha1)

/-- **The graph of `v ↦ (⊕_a)⁻¹ (⊕_a η_v)`**: `w` is the value at `v` iff `π_a w = w` and
`⊕_a η_w = ⊕_a η_v`. -/
lemma gwIsoMix_invLin_eq_iff (v w : SE 0) :
    gwIsoMix_invLin S j hD hS hF hδ0 hβ ha0 ha1 v = w ↔
      gwIsoLS_proj S j hβ hF hD a w = w ∧
        ∀ y, gwIsoG_u β a (gwIsoU_eta hD w) y = gwIsoG_u β a (gwIsoU_eta hD v) y := by
  set e := gwIsoIC_equiv S j hD hS hF hδ0 hβ ha0 ha1
  set g := gwIsoMix_glueLin hD hS hF hβ ha0 ha1 v
  constructor
  · rintro rfl
    refine ⟨(gwIsoIC_mem_fib S j hD hF hβ _).1 (e.symm g).2, fun y => ?_⟩
    have h := congrArg (fun f : gwIsoIC_H3 E (gwIsoT_surf ha0 (ha)).S =>
      (f : (gwIsoT_surf ha0 (ha)).S → E) y) (e.apply_symm_apply g)
    exact (gwIsoIC_equiv_apply S j hD hS hF hδ0 hβ ha0 ha1 _ y).symm.trans h
  · rintro ⟨hw, he⟩
    have hmem : w ∈ gwIsoIC_fib S j hD hF hβ (a := a) := (gwIsoIC_mem_fib S j hD hF hβ w).2 hw
    have h : e ⟨w, hmem⟩ = g := Subtype.ext (funext fun y => he y)
    have h' : e.symm g = ⟨w, hmem⟩ := by rw [← h, e.symm_apply_apply]
    exact congrArg Subtype.val h'

include hS hδ0 in
/-- The graph of `v ↦ (⊕_a)⁻¹ (⊕_a η_v)` is closed. -/
theorem gwIsoMix_invLin_isClosed_graph :
    IsClosed ((gwIsoMix_invLin S j hD hS hF hδ0 hβ ha0 ha1).graph : Set (SE 0 × SE 0)) := by
  have e : ((gwIsoMix_invLin S j hD hS hF hδ0 hβ ha0 ha1).graph : Set (SE 0 × SE 0)) =
      {p | gwIsoLS_proj S j hβ hF hD a p.2 = p.2} ∩
        ⋂ y, {p | gwIsoG_u β a (gwIsoU_eta hD p.2) y = gwIsoG_u β a (gwIsoU_eta hD p.1) y} := by
    ext p
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff, eq_comm, gwIsoMix_invLin_eq_iff]
    simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_iInter]
  rw [e]
  refine (isClosed_eq ((gwIsoLS_proj S j hβ hF hD a).continuous.comp continuous_snd)
    continuous_snd).inter (isClosed_iInter fun y => isClosed_eq ?_ ?_)
  · exact (gwIsoMix_continuous_glued hD β a y).comp continuous_snd
  · exact (gwIsoMix_continuous_glued hD β a y).comp continuous_fst

/-- **`v ↦ (⊕_a)⁻¹ (⊕_a η_v)` is a bounded linear operator on level `0`** (closed graph). -/
def gwIsoMix_invCLM : SE 0 →L[ℝ] SE 0 :=
  ContinuousLinearMap.ofIsClosedGraph
    (gwIsoMix_invLin_isClosed_graph S j hD hS hF hδ0 hβ ha0 ha1)

lemma gwIsoMix_invCLM_apply (v : SE 0) :
    gwIsoMix_invCLM S j hD hS hF hδ0 hβ ha0 ha1 v =
      ((gwIsoIC_equiv S j hD hS hF hδ0 hβ ha0 ha1).symm
        (gwIsoMix_glueLin hD hS hF hβ ha0 ha1 v) : SE 0) := rfl

/-- **The bounded inverse estimate for the splicing isomorphism on level `0`**: for
`0 < |a| < a₁` there is `C ≥ 0` with `‖(⊕_a)⁻¹ f‖ ≤ C ‖v‖` for every `v ∈ H^{3,δ₀}_c` with
`⊕_a η_v = f`; that is, `(⊕_a)⁻¹` is bounded for the quotient norm `inf {‖v‖ : ⊕_a η_v = f}`. -/
theorem gwIsoMix_inv_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : gwIsoIC_H3 E (gwIsoT_surf ha0 (ha)).S) (v : SE 0),
      (∀ y, gwIsoG_u β a (gwIsoU_eta hD v) y = (f : (gwIsoT_surf ha0 (ha)).S → E) y) →
        ‖((gwIsoIC_equiv S j hD hS hF hδ0 hβ ha0 ha1).symm f : SE 0)‖ ≤ C * ‖v‖ := by
  refine ⟨‖gwIsoMix_invCLM S j hD hS hF hδ0 hβ ha0 ha1‖, norm_nonneg _, fun f v hv => ?_⟩
  have hf : gwIsoMix_glueLin hD hS hF hβ ha0 ha1 v = f := Subtype.ext (funext hv)
  have h := (gwIsoMix_invCLM S j hD hS hF hδ0 hβ ha0 ha1).le_opNorm v
  rwa [gwIsoMix_invCLM_apply, hf] at h

end Inv

/-! ## 4. `v ↦ w(a, v)` is bounded linear on level `0` -/

section W

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "KO" => ScSplicing.core (gwIsoIU_splicing S j hD hF hδ0 hβ ha1)
local notation "PO" => gwIsoIU_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "GO" => gwIsoG_obj om hD hS hβ
local notation "ACT" => gwIso_actG A S δ h0 hmono

/-- The defining relation of `w(a, v)`: `π_{a₀} w = w` and `⊕_{a₀} η_w ∘ φ_a = ⊕_a η_v`. -/
def gwIsoMix_rel {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v w : SE 0) : Prop :=
  gwIsoLS_proj S j hβ hF hD a₀ w = w ∧ ∀ x,
    gwIsoG_u β a₀ (gwIsoU_eta hD w)
      ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1).φ x) =
      gwIsoG_u β a (gwIsoU_eta hD v) x

include hS hδ0 in
/-- **`w = w(a, v)` iff the defining relation holds.** -/
theorem gwIsoMix_rel_iff {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v w : SE 0) :
    gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v) = w ↔ gwIsoMix_rel S j hD hF hβ ha0 ha1 hW v w := by
  have hD' := gwIsoMix_mem_D S j hD hS hF hδ0 hβ ha0 ha1 hW v
  obtain ⟨hW', hw, he⟩ := gwIsoPb_w_spec S j hD hF hβ ha0 ha1 hD'
  constructor
  · rintro rfl
    exact ⟨hw, he⟩
  · rintro ⟨hw', he'⟩
    exact gwIsoPb_trans_w_unique S j hD hS hF hδ0 hβ ha0 ha1 hW.1 hW.2.1 hw hw'
      fun x => (he x).trans (he' x).symm

lemma gwIsoMix_rel_add {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) {v v' w w' : SE 0}
    (h : gwIsoMix_rel S j hD hF hβ ha0 ha1 hW v w)
    (h' : gwIsoMix_rel S j hD hF hβ ha0 ha1 hW v' w') :
    gwIsoMix_rel S j hD hF hβ ha0 ha1 hW (v + v') (w + w') := by
  refine ⟨by rw [map_add, h.1, h'.1], fun x => ?_⟩
  have e1 := congrFun (gwIsoIC_u_add (β := β) (a := a₀) (gwIsoU_eta hD w) (gwIsoU_eta hD w'))
    ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1).φ x)
  have e2 := congrFun (gwIsoIC_u_add (β := β) (a := a) (gwIsoU_eta hD v) (gwIsoU_eta hD v')) x
  rw [gwIsoIC_eta_add, gwIsoIC_eta_add]
  exact e1.trans (Eq.trans (congrArg₂ (· + ·) (h.2 x) (h'.2 x)) e2.symm)

lemma gwIsoMix_rel_smul {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (c : ℝ) {v w : SE 0}
    (h : gwIsoMix_rel S j hD hF hβ ha0 ha1 hW v w) :
    gwIsoMix_rel S j hD hF hβ ha0 ha1 hW (c • v) (c • w) := by
  refine ⟨by rw [map_smul, h.1], fun x => ?_⟩
  have e1 := congrFun (gwIsoIC_u_smul (β := β) (a := a₀) c (gwIsoU_eta hD w))
    ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1).φ x)
  have e2 := congrFun (gwIsoIC_u_smul (β := β) (a := a) c (gwIsoU_eta hD v)) x
  rw [gwIsoIC_eta_smul, gwIsoIC_eta_smul]
  exact e1.trans (Eq.trans (congrArg (c • ·) (h.2 x)) e2.symm)

/-- **`v ↦ w(a, v)`** for `a ∈ W`, a linear map on level `0`. -/
def gwIsoMix_wLin {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) : SE 0 →ₗ[ℝ] SE 0 where
  toFun v := gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v)
  map_add' v v' := by
    have r := fun v => (gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW v _).1 rfl
    exact (gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW _ _).2
      (gwIsoMix_rel_add S j hD hF hβ ha0 ha1 hW (r v) (r v'))
  map_smul' c v := by
    have r := (gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW v _).1 rfl
    exact (gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW _ _).2
      (gwIsoMix_rel_smul S j hD hF hβ ha0 ha1 hW c r)

include hS hδ0 in
/-- The graph of `v ↦ w(a, v)` is closed. -/
theorem gwIsoMix_wLin_isClosed_graph {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) :
    IsClosed ((gwIsoMix_wLin S j hD hS hF hδ0 hβ ha0 ha1 hW).graph : Set (SE 0 × SE 0)) := by
  set φ := gwIsoPa_isoShape ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1
  have e : ((gwIsoMix_wLin S j hD hS hF hδ0 hβ ha0 ha1 hW).graph : Set (SE 0 × SE 0)) =
      {p | gwIsoLS_proj S j hβ hF hD a₀ p.2 = p.2} ∩
        ⋂ x, {p | gwIsoG_u β a₀ (gwIsoU_eta hD p.2) (φ.φ x) =
          gwIsoG_u β a (gwIsoU_eta hD p.1) x} := by
    ext p
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff, eq_comm]
    exact (gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW p.1 p.2).trans
      ⟨fun h => ⟨h.1, mem_iInter.2 h.2⟩, fun h => ⟨h.1, mem_iInter.1 h.2⟩⟩
  rw [e]
  refine (isClosed_eq ((gwIsoLS_proj S j hβ hF hD a₀).continuous.comp continuous_snd)
    continuous_snd).inter (isClosed_iInter fun x => isClosed_eq ?_ ?_)
  · exact (gwIsoMix_continuous_glued hD β a₀ (φ.φ x)).comp continuous_snd
  · exact (gwIsoMix_continuous_glued hD β a x).comp continuous_fst

/-- **`v ↦ w(a, v)` is a bounded linear operator on level `0`**, for every `a ∈ W`. -/
def gwIsoMix_wCLM {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) : SE 0 →L[ℝ] SE 0 :=
  ContinuousLinearMap.ofIsClosedGraph
    (gwIsoMix_wLin_isClosed_graph S j hD hS hF hδ0 hβ ha0 ha1 hW)

lemma gwIsoMix_wCLM_apply {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v : SE 0) :
    gwIsoMix_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hW v = gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v) :=
  rfl

include hS hδ0 in
/-- **`v ↦ w(a, v)` is continuous on level `0`**, for every `a ∈ W`. -/
theorem gwIsoMix_w_continuous {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) :
    Continuous fun v : SE 0 => gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v) :=
  (gwIsoMix_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hW).continuous

include hS hδ0 in
/-- **The bound `‖w(a, v)‖ ≤ C_a ‖v‖`** for every `a ∈ W`. -/
theorem gwIsoMix_w_bound {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : SE 0, ‖gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v)‖ ≤ C * ‖v‖ :=
  ⟨‖gwIsoMix_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hW‖, norm_nonneg _,
    (gwIsoMix_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hW).le_opNorm⟩

include hS hδ0 in
/-- **`w(a, v)` lies in the core fibre `K_{a₀}`.** -/
theorem gwIsoMix_w_mem {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v : SE 0) :
    gwIsoLS_proj S j hβ hF hD a₀ (gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v)) =
      gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v) :=
  ((gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW v _).1 rfl).1

include hS hδ0 in
/-- **At `a = a₀`, `v ↦ w(a₀, v)` is the identity on `K_{a₀}`.** -/
theorem gwIsoMix_w_self (v : SE 0) (hv : gwIsoLS_proj S j hβ hF hD a₀ v = v) :
    gwIsoPb_w S j hD hF hβ ha0 ha1 (a₀, v) = v :=
  congrArg Prod.snd (gwIsoPb_tmap_self S j hD hS hF hδ0 hβ ha0 ha1 v hv).2

include hS hδ0 in
/-- **Theorem 3.13 for the mixed pair `(Ψ, Ψ')`, the part that is proved**: over the open set
`W ∋ a₀`, `Ψ(a, v) ≅ Ψ'(q')` iff `q'` is `(τ̃(a) - τ₀, w(a, v))` or `(τ̃(a) - τ₀, R w(a, v))`,
for every `v ∈ H^{3,δ₀}_c` (the domain of the transition map is all of `W × H^{3,δ₀}_c`); the
first component `(a, v) ↦ τ̃(a) - τ₀` is sc-smooth; for every `a ∈ W`, `v ↦ w(a, v)` is a bounded
linear operator on level `0` with values in `K_{a₀}`, the identity on `K_{a₀}` at `a = a₀`. -/
theorem gwIsoMix_thm313_partial :
    IsOpen (gwIsoPa_W a₀) ∧ a₀ ∈ gwIsoPa_W a₀ ∧
      gwIsoPb_D S j hD hF hβ ha0 ha1 = {p : ℂ × SE 0 | p.1 ∈ gwIsoPa_W a₀} ∧
      (∀ {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v : SE 0) (q' : KO),
        Nonempty (StableMap.Iso (GO (gwIsoPa_W_ne hW) hW.2.1 v) (PO q')) ↔
          (q'.1 = gwIsoPb_tmap S j hD hF hβ ha0 ha1 (a, v) ∨
            q'.1 = Prod.map id (ACT (Multiplicative.ofAdd 1) 0)
              (gwIsoPb_tmap S j hD hF hβ ha0 ha1 (a, v)))) ∧
      IsScSmooth (F := ScBanach.const ℂ)
        {p : ((ScBanach.const ℂ).prod SE) 0 | p.1 ∈ gwIsoPa_V a₀}
        (fun p => (gwIsoPa_shape a₀ p.1 : (ScBanach.const ℂ) 0)) ∧
      (∀ {a : ℂ}, a ∈ gwIsoPa_W a₀ → ∃ T : SE 0 →L[ℝ] SE 0,
        ∀ v, T v = gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v) ∧
          gwIsoLS_proj S j hβ hF hD a₀ (T v) = T v) ∧
      ∀ v : SE 0, gwIsoLS_proj S j hβ hF hD a₀ v = v →
        gwIsoPb_w S j hD hF hβ ha0 ha1 (a₀, v) = v := by
  refine ⟨gwIsoPa_isOpen_W a₀, gwIsoPa_mem_W ha0 (ha),
    gwIsoMix_D_eq S j hD hS hF hδ0 hβ ha0 ha1, fun {a} hW v q' => ?_,
    gwIsoPa_shape_isScSmooth a₀ SE, fun {a} hW => ⟨gwIsoMix_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hW,
      fun v => ⟨rfl, gwIsoMix_w_mem S j hD hS hF hδ0 hβ ha0 ha1 hW v⟩⟩,
    gwIsoMix_w_self S j hD hS hF hδ0 hβ ha0 ha1⟩
  rw [gwIsoPb_trans_graph om S j hD hS hF hδ0 hβ ha0 ha1 hW v q']
  exact ⟨fun h => h.2, fun h => ⟨gwIsoMix_mem_D S j hD hS hF hδ0 hβ ha0 ha1 hW v, h⟩⟩

end W

/-! ## 5. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **All hypotheses are satisfiable**: there are an atlas with an involution, a neck, weights
with `0 < δ₀`, the cut-off `stdCutoff` and `a₀ ≠ 0` with `|a₀| < a₁`; for them the bounded
inverse estimate `gwIsoMix_inv_bound` (at `a₀`) and `gwIsoMix_thm313_partial` hold. -/
theorem gwIsoMix_witness :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ (f : gwIsoIC_H3 E (gwIsoT_surf ha0 (gwIsoKP_a1_half hF ha1)).S)
          (v : sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD 0),
          (∀ y, gwIsoG_u stdCutoff a₀ (gwIsoU_eta hD v) y =
            (f : (gwIsoT_surf ha0 (gwIsoKP_a1_half hF ha1)).S → E) y) →
          ‖((gwIsoIC_equiv S j hD hS hF nodeWeights_spec.1 isCutoff_stdCutoff ha0 ha1).symm f :
            sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD 0)‖ ≤
              C * ‖v‖) ∧
      gwIsoPb_D S j hD hF isCutoff_stdCutoff ha0 ha1 =
        {p | p.1 ∈ gwIsoPa_W a₀} := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  have hD := gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS
  have ha1 := gwIsoKP_a1_pos (A := A) hF
  set a : ℂ := ((gwIsoKP_a1 A hF / 2 : ℝ) : ℂ)
  have hna : ‖a‖ = gwIsoKP_a1 A hF / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlt : ‖a‖ < gwIsoKP_a1 A hF := by rw [hna]; linarith
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at hna; linarith
  exact ⟨A, S, j, hD, hS, hF, a, ha0, hlt,
    gwIsoMix_inv_bound S j hD hS hF nodeWeights_spec.1 isCutoff_stdCutoff ha0 hlt,
    gwIsoMix_D_eq S j hD hS hF nodeWeights_spec.1 isCutoff_stdCutoff ha0 hlt⟩

end Witness

end GWMemoir
