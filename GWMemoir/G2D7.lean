import GWMemoir.G2D6
import GWMemoir.G1YE7
import GWMemoir.G1YD8
import GWMemoir.G1YF2
import GWMemoir.GwIsoFormSaThm

/-!
# The bundle over the node chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 and §3.6 (pp. 91–98), at
the self-node of the sphere, for maps into `E/Λ`, read through the 2021 book, Definition 17.7.1.

* `g2d_smooth_descend`: a map is sc-smooth when its composition with a surjective local
  sc-diffeomorphism is; `g2d_na_smooth`, `g2d_torSh_smooth`: the shape coordinates `a` and `τ` of
  the node chart and of the torus charts are sc-smooth.
* **`g2d_f_act`**: the generator of `ℤ/2` acts on the readings by `f ↦ -(f ∘ R)`.
* `g2dNs a f`: the form on the domain over `a` with reading `f`: the form `f` on the sphere with
  nodes `±e₂` for `a = 0`, and the form with value `⊕̂_a f` on `∂_s` on `S_a` for `a ≠ 0`;
  **`g2dNs_rel`**: over the automorphism `R` (resp. `R_a`) the forms of `-(f ∘ R)` and `f`
  correspond.
* **`g2dNode`**: the bundle data over the node chart: total space `{(q, ξ) : P_a ξ = ξ}`,
  `a = a(q)`, the group `ℤ/2` acting by the pull-back of forms.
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

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. The shape coordinates are sc-smooth -/

section Desc

/-- **Descent of sc-smoothness** along a surjective local sc-diffeomorphism. -/
theorem g2d_smooth_descend {X Y Z : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [TopologicalSpace Z] [T2Space Z]
    [ParacompactSpace Z] {PX : MPolyfold X} {PY : MPolyfold Y} {PZ : MPolyfold Z} {p : X → Y}
    (hp : PX.IsLocalScDiffeo PY p) (hs : Surjective p) {g : Y → Z}
    (hg : PX.IsScSmoothMap PZ (g ∘ p)) : PY.IsScSmoothMap PZ g := by
  refine MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun y _ => ?_
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨U, V, h, hxU, hd⟩ := hp x
  refine ⟨V, hd.isScSmoothOn_inv.isOpen, hd.mapsTo hxU, subset_univ _, ?_⟩
  refine (MPolyfold.IsScSmoothOn.comp (g := g ∘ p) (U' := univ) hg hd.isScSmoothOn_inv
    (mapsTo_univ _ _)).congr fun z hz => ?_
  exact congrArg g (hd.right_inv z hz)

/-- On an sc-retract the first coordinate is sc-smooth. -/
theorem g2d_fst_smooth {W : ScBanach} {C O : Set (((ScBanach.const ℂ).prod W) 0)}
    (hO : IsScRetract ((ScBanach.const ℂ).prod W) C O) (o₀ : O) :
    (saUPolyR hO o₀).IsScSmoothMap (g2dSc (ScBanach.const ℂ)) fun x => x.down.1.1 :=
  g2d_smooth_op (g2d_smooth_chart (ψ := saURetractChart hO o₀)
    ((saUPolyR hO o₀).isChart_of_mem (mem_singleton _)) rfl) ((ScBanach.const ℂ).prodFstOp W)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

/-- **The gluing parameter `a` is sc-smooth on the node chart.** -/
theorem g2d_na_smooth : (g1ydNPoly L S j hD hF hδ0 hβ).IsScSmoothMap (g2dSc (ScBanach.const ℂ))
    (g1ydNa L S j hD hF hδ0 hβ) := by
  refine g2d_smooth_descend (g1ydNP_isLocalScDiffeo L S j hD hF hδ0 hβ)
    (g1ydNP_surjective L S j hD hF hδ0 hβ) ?_
  exact (g2d_fst_smooth (gwIsoLS_isScRetract_core S j hβ hF hD hδ0)
    (gwIsoLF_o0 S j hD hF hδ0 hβ)).congr fun x _ => (g1ydNa_mk L S j hD hF hδ0 hβ x).symm

/-- **The shape `τ` is sc-smooth on the torus charts.** -/
theorem g2d_torSh_smooth : (g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1).P.IsScSmoothMap
    (g2dSc (ScBanach.const ℂ))
      fun z => ((g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1).sh z).1 := by
  refine g2d_smooth_descend (g1ydTP_isLocalScDiffeo L S j hD hF hδ0 hβ hc1)
    (g1ydTP_surjective L S j hD hF hδ0 hβ hc1) ?_
  exact (g2d_fst_smooth (g1ya_tor_isScRetract S j hD hF hδ0 hβ hc1)
    (g1ya_tor_o0 S j hD hF hδ0 hβ hc1)).congr fun x _ =>
      (congrArg (fun t : G1ybSh => t.1) (g1ye_sh_mk L S j hD hF hδ0 hβ hc1 x)).symm

end Desc

/-! ## 2. The action of `ℤ/2` on the readings -/

section Act

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)

local notation "XX" => G1zaX J δ h0 hmono hS hF

lemma g2d_act_act (f : S2 → E) : gwIsoFHG_act (gwIsoFHG_act f) = f := by
  funext y
  simp only [gwIsoFHG_act, neg_neg]
  rw [gwIso_R_R]

/-- The reading of a vector vanishes at `±e₂`. -/
lemma g2d_f_vals (x : (XX) 0) : g1za_f J F hS hF x ∈ gwIsoCmp_vals E :=
  ⟨g1za_f_pt2 J F hS hF x, g1za_f_neg J F hS hF x⟩

/-- **The generator of `ℤ/2` acts by `f ↦ -(f ∘ R)` on the readings.** -/
theorem g2d_f_act {g : Multiplicative (ZMod 2)} (hg : Multiplicative.toAdd g ≠ 0) (x : (XX) 0) :
    g1za_f J F hS hF
      (gwIsoFA_actG J A S δ h0 hmono (gwIsoFD_formsDense J hF hS δ h0 hmono) g 0 x) =
      gwIsoFHG_act (g1za_f J F hS hF x) := by
  have hv := g1za_mem_space J hS hF x
  have h1 := gwIsoCmpA_glue_mem_reg J hS hF F hv
  have h2 := gwIsoCmpA_isFormRep_glue J (gwIsoKD_charts_of_std hF hS) F hF hv
  have h3 := gwIsoFA_isFormRep_pull (S := S) h2
  have e := gwIsoFA_actG_val J A S δ h0 hmono (gwIsoFD_formsDense J hF hS δ h0 hmono) g 0 x
  rw [if_neg hg] at e
  have h4 : gwIsoFA_pull (gwIsoCmpA_glue J F x.1) ∈ gwIsoCmp_reg J A δ h0 hmono := by
    have hr := gwIsoCmp_read_pull (gwIsoCmpA_glue J F x.1)
    refine ⟨gwIsoCmpS_pull_mem_forms J h1.1, fun y hy => ?_, fun y hy hn => ?_, _, h3⟩
    · rw [hr]
      have hy' : ¬ gwIsoCmp_nd (gwIso_R y) := fun h => hy (gwIsoCmp_R_nd.1 h)
      exact ((h1.2.1 _ hy').comp gwIso_R.continuous.continuousAt).neg
    · rw [hr]
      have h := gwIsoFHG_hloc_R hn (h1.2.2.1 _ (gwIsoFHG_R_ne_pt2 hn) (gwIsoFHG_R_ne_neg hy))
      exact gwIsoFHS_hloc_clm h (-ContinuousLinearMap.id ℝ E)
  change g1za_rd J F (Subtype.val (gwIsoFA_actG J A S δ h0 hmono _ g 0 x)) = _
  rw [e, g1za_rd_eq F hS hF h4 h3, gwIsoCmp_read_pull]
  rfl

end Act

/-! ## 3. The forms on the domains `S_a`, `a ≥ 0` -/

section Ns

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) (J₀ : E →L[ℝ] E) (β : ℝ → ℝ)

/-- The pull-back along the identity. -/
lemma g2d_pull_refl {m : ℕ} {X : NodalSurface m} (θ : Form E X) :
    (NodalSurface.Iso.refl X).pullbackForm θ = θ := by
  funext x
  have h : (NodalSurface.Iso.refl X).T x = ContinuousLinearMap.id ℝ _ :=
    mfderiv_id (I := 𝓘(ℝ, E2)) (x := x)
  change (θ x).comp ((NodalSurface.Iso.refl X).T x) = θ x
  rw [h]
  exact ContinuousLinearMap.comp_id _

/-- **The form with reading `f` over the gluing parameter `a`**: on the nodal sphere for `a = 0`; on
`S_a` the form with value `⊕̂_a f` on `∂_s` for `a ≠ 0`. -/
def g2dNs (a : ℂ) (ha : ‖a‖ < 1 / 2) (f : S2 → E) : G2dSig E :=
  if h : a = 0 then ⟨sphereNode, gwIsoCmp_form J f⟩
  else ⟨gwIsoT_surf h ha, g2d_ofVal J₀ (gwIsoT_surf h ha) (gwIsoG_u β a f)⟩

lemma g2dNs_zero {a : ℂ} (ha : ‖a‖ < 1 / 2) (h : a = 0) (f : S2 → E) :
    g2dNs J J₀ β a ha f = ⟨sphereNode, gwIsoCmp_form J f⟩ := dif_pos h

lemma g2dNs_ne {a : ℂ} (ha : ‖a‖ < 1 / 2) (h : a ≠ 0) (f : S2 → E) :
    g2dNs J J₀ β a ha f =
      ⟨gwIsoT_surf h ha, g2d_ofVal J₀ (gwIsoT_surf h ha) (gwIsoG_u β a f)⟩ := dif_neg h

/-- **The pull-back along `R` of the form with reading `-(f ∘ R)` is the form with reading `f`.** -/
theorem g2d_pull_R {f : S2 → E} (hf : f ∈ gwIsoCmp_vals E) :
    gwIso_Rn.pullbackForm (gwIsoCmp_form J (gwIsoFHG_act f)) = gwIsoCmp_form J f := by
  have hf' : gwIsoFHG_act f ∈ gwIsoCmp_vals E :=
    ⟨by simp only [gwIsoFHG_act, gwIso_R_pt2, hf.2, neg_zero],
      by simp only [gwIsoFHG_act, gwIso_R_neg_pt2, hf.1, neg_zero]⟩
  have h1 := gwIsoCmp_form_read J
    (gwIsoCmpS_pull_mem_forms J (gwIsoCmp_form_mem J (gwIsoFHG_act f)))
  rw [gwIsoCmp_read_pull, gwIsoCmp_read_form J hf', g2d_act_act] at h1
  exact h1.symm

variable {J₀} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) {β} (hβ : IsCutoff β)

include hsq hβ in
/-- **The same on `S_a`, along `R_a`.** -/
theorem g2d_pull_Ra {a : ℂ} (h : a ≠ 0) (ha : ‖a‖ < 1 / 2) (f : S2 → E) :
    (gwIsoT_Rn h ha).pullbackForm
        (g2d_ofVal J₀ (gwIsoT_surf h ha) (gwIsoG_u β a (gwIsoFHG_act f))) =
      g2d_ofVal J₀ (gwIsoT_surf h ha) (gwIsoG_u β a f) := by
  have e := g2d_pull_of hsq (gwIsoT_Rn h ha) (c := -1) (gwIsoT_Rdiffeo_mfderiv h ha)
    (gwIsoG_u β a (gwIsoFHG_act f))
  refine e.trans (congrArg _ (funext fun x => ?_))
  have h1 := gwIsoFHG_glue_act hβ (a := a) (gwIsoFHG_act f) x
  rw [g2d_act_act] at h1
  have h2 : g2d_mul J₀ (conj (-1 : ℂ)) (gwIsoG_u β a (gwIsoFHG_act f) (gwIsoT_Rsa a x)) =
      -gwIsoG_u β a (gwIsoFHG_act f) (gwIsoT_Rsa a x) := by
    rw [map_neg, map_one, g2d_mul_neg_one]
  have h3 : (gwIsoT_Rn h ha).φ x = gwIsoT_Rsa a x := gwIsoT_Rn_apply h ha x
  exact (congrArg (fun y => g2d_mul J₀ (conj (-1 : ℂ)) (gwIsoG_u β a (gwIsoFHG_act f) y)) h3).trans
    (h2.trans h1.symm)

end Ns

/-! ## 4. The bundle data over the node chart -/

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "OM" => flatOmega L hsq hskew
local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ
local notation "NP" => g1ydNP L S j hD hF hδ0 hβ
local notation "NA" => g1ydNa L S j hD hF hδ0 hβ
local notation "NMor" => g1ydNMor L hsq hskew S j hD hS hF hδ0 hδ hβ
local notation "AG" => gwIsoFA_actG J A S δ h0 hmono (gwIsoFD_formsDense J hF hS δ h0 hmono)
local notation "ff" => g1za_f J F hS hF

/-- **The forms over `Ψ(g, q)`** on the node chart: `Ψ(g, q)^*` of the form of `g ∗ ξ` is the form
of `ξ`. -/
theorem g2dNs_rel (g : GwIsoUG) (z : G1ydNO L S j hD hF hδ0 hβ) (ξ : (XX) 0)
    (h1 : ‖NA z‖ < 1 / 2) :
    G2dRel (NMor g z) (g2dNs J J₀ β (NA z) h1 (ff ξ))
      (g2dNs J J₀ β (NA z) h1 (ff (AG g.down 0 ξ))) := by
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 hβ z
  have ea := g1ydNa_mk L S j hD hF hδ0 hβ x
  have hlt : ‖x.down.1.1‖ < 1 / 2 := ea ▸ h1
  have e2 : ∀ f : S2 → E,
      g2dNs J J₀ β (NA (NP x)) h1 f = g2dNs J J₀ β x.down.1.1 hlt f := fun f => by
    congr 1
  rw [e2, e2, g1ydNMor_mk]
  have hone : ∀ {g' : Multiplicative (ZMod 2)}, Multiplicative.toAdd g' = 0 →
      AG g' 0 ξ = ξ := fun {g'} hg => by
    have : g' = 1 := Multiplicative.toAdd.injective hg
    rw [this]
    exact gwIsoFA_actG_one J A S δ h0 hmono _ 0 ξ
  by_cases h : x.down.1.1 = 0
  · rw [g2dNs_zero J J₀ β hlt h, g2dNs_zero J J₀ β hlt h,
      gwIsoLF_morG_zero OM S j hD hS hF hδ0 hδ hβ g.down h]
    refine ⟨gwIsoCmp_form J (ff ξ), gwIsoCmp_form J (ff (AG g.down 0 ξ)), rfl, rfl, ?_⟩
    change (gwIsoU_dIso g.down).pullbackForm _ = _
    unfold gwIsoU_dIso
    by_cases hg : Multiplicative.toAdd g.down = 0
    · rw [if_pos hg, hone hg]
      exact g2d_pull_refl _
    · rw [if_neg hg, g2d_f_act J S F hS hF hg]
      exact g2d_pull_R J (g2d_f_vals J F hS hF ξ)
  · rw [g2dNs_ne J J₀ β hlt h, g2dNs_ne J J₀ β hlt h,
      gwIsoLF_morG_ne OM S j hD hS hF hδ0 hδ hβ g.down h]
    refine ⟨g2d_ofVal J₀ (gwIsoT_surf h hlt) (gwIsoG_u β x.down.1.1 (ff ξ)),
      g2d_ofVal J₀ (gwIsoT_surf h hlt) (gwIsoG_u β x.down.1.1 (ff (AG g.down 0 ξ))), rfl, rfl, ?_⟩
    change (gwIsoT_dIso h hlt g.down).pullbackForm _ = _
    unfold gwIsoT_dIso
    by_cases hg : Multiplicative.toAdd g.down = 0
    · rw [if_pos hg, hone hg]
      exact g2d_pull_refl _
    · rw [if_neg hg, g2d_f_act J S F hS hF hg]
      exact g2d_pull_Ra hsq hβ h hlt (ff ξ)

/-- On the fibre over `a` the form determines the vector. -/
theorem g2dNs_inj {a : ℂ} (ha : ‖a‖ < gwIsoKP_a1 A hF) {ξ η : (XX) 0}
    (hξ : ξ ∈ gwIsoFB_L (FAM) a) (hη : η ∈ gwIsoFB_L (FAM) a)
    (h : g2dNs J J₀ β a (gwIsoKP_a1_half hF ha) (ff ξ) =
      g2dNs J J₀ β a (gwIsoKP_a1_half hF ha) (ff η)) : ξ = η := by
  by_cases h0' : a = 0
  · rw [g2dNs_zero J J₀ β _ h0', g2dNs_zero J J₀ β _ h0'] at h
    have h1 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    refine g1za_f_inj J F hS hF ?_
    rw [← gwIsoCmp_read_form J (g2d_f_vals J F hS hF ξ), h1,
      gwIsoCmp_read_form J (g2d_f_vals J F hS hF η)]
  · rw [g2dNs_ne J J₀ β _ h0', g2dNs_ne J J₀ β _ h0'] at h
    have h1 := g2d_ofVal_injective (J₀ := J₀) _ (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    refine g2d_H_ext J F hS hF hβ h0' (gwIsoKP_a1_half hF ha)
      ((g2d_mem_L J S j F hS hF hβ h0' ha ξ).1 hξ) ((g2d_mem_L J S j F hS hF hβ h0' ha η).1 hη) ?_
    funext t
    exact congrFun h1 _

variable {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  (hN : range (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ) ⊆ Ob)

/-- The parameter `a` of an object of the node chart. -/
def g2dNodeA (z : G1ydNO L S j hD hF hδ0 hβ) : ULift.{1} (gwIsoFB_D (FAM)) :=
  ULift.up ⟨NA z, g1yf_na_lt L S j hD hF hδ0 hβ z⟩

/-- The form of a vector over an object of the node chart. -/
def g2dNodeSg (z : G1ydNO L S j hD hF hδ0 hβ) (ξ : (XX) 0) : G2dSig E :=
  g2dNs J J₀ β (NA z) (gwIsoKP_a1_half hF (g1yf_na_lt L S j hD hF hδ0 hβ z)) (ff ξ)

lemma g2dNodeSg_congr {z z' : G1ydNO L S j hD hF hδ0 hβ} (h : NA z' = NA z) (ξ : (XX) 0) :
    g2dNodeSg L J (J₀ := J₀) S j hD F hS hF hδ0 hβ z' ξ =
      g2dNodeSg L J (J₀ := J₀) S j hD F hS hF hδ0 hβ z ξ := by
  unfold g2dNodeSg
  congr 1

lemma g2dNodeA_smul (g : (g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN).G)
    (z : (g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN).O) :
    g2dNodeA L J S j (h0 := h0) (hmono := hmono) hD hS hF hδ0 hβ (g • z) =
      g2dNodeA L J S j (h0 := h0) (hmono := hmono) hD hS hF hδ0 hβ z :=
  ULift.ext _ _ (Subtype.ext (g1ydNa_smul L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN g z))

lemma g2dNode_mem (g : GwIsoUG) (a : ℂ) {ξ : (XX) 0} (hξ : ξ ∈ gwIsoFB_L (FAM) a) :
    AG g.down 0 ξ ∈ gwIsoFB_L (FAM) a := by
  refine (gwIsoFB_mem_L (FAM)).2 ?_
  exact ((FAM).comm g.down a ξ).trans (congrArg _ ((gwIsoFB_mem_L (FAM)).1 hξ))

lemma g2dNodeSg_rel (g : (g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN).G)
    (z : (g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN).O) (ξ : (XX) 0) :
    G2dRel ((g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN).mor (g, z)).1
      (g2dNodeSg L J (J₀ := J₀) S j hD F hS hF hδ0 hβ z ξ)
      (g2dNodeSg L J (J₀ := J₀) S j hD F hS hF hδ0 hβ (g • z)
        (AG (show GwIsoUG from g).down 0 ξ)) := by
  have h := g2dNs_rel L J hsq hskew S j hD F hS hF hδ0 hδ hβ g z ξ
    (gwIsoKP_a1_half hF (g1yf_na_lt L S j hD hF hδ0 hβ z))
  rw [g2dNodeSg_congr L J S j hD F hS hF hδ0 hβ
    (g1ydNa_smul L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN g z)]
  exact h

/-- **The bundle over the node chart** (Definition 17.7.1): the fibre over `q` is `P_a(X)`,
`a = a(q)`; the group `ℤ/2` acts by the pull-back of forms, `f ↦ -(f ∘ R)` on the readings. -/
def g2dNode : G2dCh (g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN) (FAM) where
  a := g2dNodeA L J S j hD hS hF hδ0 hβ
  a_smooth := g2d_toD (FAM) (g2d_na_smooth L S j hD hF hδ0 hβ)
  a_smul := g2dNodeA_smul L J hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN
  act := fun (g : GwIsoUG) => AG g.down
  act_one ξ := gwIsoFA_actG_one J A S δ h0 hmono _ 0 ξ
  act_mul := fun (g h : GwIsoUG) ξ => gwIsoFA_actG_mul J A S δ h0 hmono _ g.down h.down 0 ξ
  act_mem := fun (g : GwIsoUG) _ _ hξ => g2dNode_mem J S j hS hF hβ g _ hξ
  sg := g2dNodeSg L J (J₀ := J₀) S j hD F hS hF hδ0 hβ
  sg_inj := fun (z : G1ydNO L S j hD hF hδ0 hβ) _ hξ _ hη h =>
    g2dNs_inj J S j F hS hF hβ (g1yf_na_lt L S j hD hF hδ0 hβ z) hξ hη h
  sg_rel g z ξ _ := g2dNodeSg_rel L J hsq hskew S j hD F hS hF hδ0 hδ hβ hfin hN g z ξ

end Node

end GWMemoir
