import GWMemoir.GwIsoFormHatGlue
import GWMemoir.GwIsoFormThm
import GWMemoir.GwIsoMixCont

/-!
# Memoir Theorem 1.10 for the self-node, with the forms on the torus `S_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10 (p. 9), §2.4
(the hat gluing, Theorem 2.50, pp. 49–52), §3.1 (the fibre `H^{2,δ₀}(S, Λ^{0,1} ⊗ u*TQ)` of
p. 66, the action of `R(z) = 1/z`, Definition 3.11) and §3.6, at the self-node of `sphereNode`
along the constant map `u ≡ 0` into `Q = E`.

* **`gwIsoFH_equiv`**: for `0 < |a| < 1/2` and every `k`, the hat gluing `⊕̂_a` is a linear
  bijection from the readings on `∂_s` of the `(0,1)`-forms in `ker ⊖̂_a`, locally `H^k` off the
  nodal points (`gwIsoFHG_dom`), onto the `(0,1)`-forms on `S_a`, anti-linear for `J(0)` and
  locally `H^k` (`gwIsoFHS_forms`).  The form `⊕̂_a f` has the value `⊕̂_a f` on `∂_s`
  (`gwIsoFH_equiv_val`).
* **`gwIsoFH_equiv_act`**: it carries the pull-back along `R` (on the readings, `f ↦ -(f ∘ R)`)
  to the pull-back along `R_a`; in particular `R_a` keeps the forms of class `H^k_loc` on `S_a`
  (`gwIsoFH_pull_mem`).
* **`gwIsoFH_reg`**: on level `m`, if `⊕̂_a f` is of class `H^{2+m}_loc` on `S_a`, then `f` is
  locally `H^{2+m}` off the nodal points.
* **`memoir_theorem_1_10_gwIsoLen_onSa_partial`**: the conclusion of
  `memoir_theorem_1_10_gwIsoLen`, with the fibre `X₀` over `a = 0` and, over each
  `q = (a, v)` with `a ≠ 0`, the `ℤ/2`-equivariant linear bijection `⊕̂_a` from the readings in
  `ker ⊖̂_a` onto the forms on `S_a`.
* `gwIsoFH_witness`: the hypotheses can be met, and the spaces are not zero.

## Scope

The bundle of `memoir_theorem_1_10_gwIsoLen` has the fibre `Π_a(X₀) = {v : ⊖̂_{ρ(a)} P_k v = 0}`
over `q = (a, v)`, a subspace of the block space of the forms on the nodal sphere.  The
bijection here starts from the readings `f = ξ(∂_s)` of forms on `S²` in the kernel of the same
`⊖̂_a` (same cut-off `β`, length `φ(|a|) + 2` and twist), not from the block tuples `v`.  Matching
the two needs: that every `v ∈ Π_a(X₀)` represents a form whose reading on `∂_s` is continuous and
locally `H²` off `±e₂`, and that the representatives of these forms lie in the blocks.  This
comparison is not formalized here, so the fibre of the bundle is not replaced by the forms on
`S_a` in the statement of Theorem 1.10.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace GWMemoir

open Neck BasicConstruction StrongBundle

/-! ## 1. The hat gluing onto the forms on `S_a` -/

section Forms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0)
  (ha : ‖a‖ < 1 / 2) (k : ℕ)

local notation "Sa" => NodalSurface.S (gwIsoT_surf ha0 ha)

/-- **The hat gluing of the forms onto `S_a`** (§2.4, Theorem 2.50, at the self-node): the
readings on `∂_s` of the forms in `ker ⊖̂_a`, locally `H^k` off `±e₂`, are carried by `⊕̂_a`
bijectively onto the `(0,1)`-forms on the torus `S_a`, anti-linear for `J(0)` and locally `H^k`. -/
def gwIsoFH_equiv : gwIsoFHG_dom (E := E) β a k ≃ₗ[ℝ] gwIsoFHS_forms J ha0 ha k :=
  (gwIsoFHG_equiv hβ ha0 ha k).trans (gwIsoFHS_formEquiv J ha0 ha k).symm

/-- **The form `⊕̂_a f`** is the form on `S_a` with the value `⊕̂_a f` on `∂_s` (and
`-J(0) ⊕̂_a f` on `∂_t`). -/
theorem gwIsoFH_equiv_val (f : gwIsoFHG_dom (E := E) β a k) :
    (gwIsoFH_equiv J hβ ha0 ha k f : Form E (gwIsoT_surf ha0 ha)) =
      gwIsoFHS_ofVal J ha0 ha (fun x : Sa => gwIsoG_u β a f.1 x) := rfl

theorem gwIsoFH_equiv_e0 (f : gwIsoFHG_dom (E := E) β a k) (x : Sa) :
    (gwIsoFH_equiv J hβ ha0 ha k f : Form E (gwIsoT_surf ha0 ha)) x gwIsoFHS_e0 =
      gwIsoG_u β a f.1 x :=
  gwIsoFHS_ofVal_e0 _ x

/-- **`⊕̂_a` is `ℤ/2`-equivariant**: the pull-back along `R` of the forms on `S²`, read on `∂_s`
as `f ↦ -(f ∘ R)`, goes to the pull-back along `R_a` of the forms on `S_a`. -/
theorem gwIsoFH_equiv_act (f : gwIsoFHG_dom (E := E) β a k) :
    (gwIsoFH_equiv J hβ ha0 ha k ⟨gwIsoFHG_act f.1, gwIsoFHG_act_mem hβ ha0 ha f.2⟩ :
        Form E (gwIsoT_surf ha0 ha)) =
      (gwIsoT_Rn ha0 ha).pullbackForm (gwIsoFH_equiv J hβ ha0 ha k f : Form E _) := by
  rw [gwIsoFH_equiv_val, gwIsoFHS_pull_eq_ofVal]
  congr 1
  funext x
  exact (gwIsoFHG_glue_act hβ f.1 x).trans
    (congrArg Neg.neg (gwIsoFH_equiv_e0 J hβ ha0 ha k f _).symm)

include hβ in
/-- **`R_a` keeps the forms of class `H^k_loc` on `S_a`.** -/
theorem gwIsoFH_pull_mem (ξ : gwIsoFHS_forms J ha0 ha k) :
    (gwIsoT_Rn ha0 ha).pullbackForm ξ.1 ∈ gwIsoFHS_forms J ha0 ha k := by
  obtain ⟨f, rfl⟩ := (gwIsoFH_equiv J hβ ha0 ha k).surjective ξ
  rw [← gwIsoFH_equiv_act]
  exact Submodule.coe_mem _

/-- **The pull-back along `R_a` as a linear map of the forms on `S_a`.** -/
def gwIsoFH_pullL : gwIsoFHS_forms J ha0 ha k →ₗ[ℝ] gwIsoFHS_forms J ha0 ha k where
  toFun ξ := ⟨_, gwIsoFH_pull_mem J hβ ha0 ha k ξ⟩
  map_add' _ _ := Subtype.ext (funext fun _ => ContinuousLinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ => ContinuousLinearMap.ext fun _ => rfl)

/-- **The pull-back along `R` as a linear map of the readings.** -/
def gwIsoFH_actL : gwIsoFHG_dom (E := E) β a k →ₗ[ℝ] gwIsoFHG_dom (E := E) β a k where
  toFun f := ⟨_, gwIsoFHG_act_mem hβ ha0 ha f.2⟩
  map_add' f g := Subtype.ext (funext fun y => by simp [gwIsoFHG_act, add_comm])
  map_smul' c f := Subtype.ext (funext fun y => by simp [gwIsoFHG_act])

/-- **`⊕̂_a ∘ R^* = R_a^* ∘ ⊕̂_a`** as linear maps. -/
theorem gwIsoFH_equiv_comp_act :
    (gwIsoFH_equiv J hβ ha0 ha k).toLinearMap ∘ₗ gwIsoFH_actL hβ ha0 ha k =
      gwIsoFH_pullL J hβ ha0 ha k ∘ₗ (gwIsoFH_equiv J hβ ha0 ha k).toLinearMap :=
  LinearMap.ext fun f => Subtype.ext (gwIsoFH_equiv_act J hβ ha0 ha k f)

variable {k}

/-- **The level-wise regularity** (level `m`, `k = 2 + m`): a reading in the domain for `H²` whose
hat-glued form on `S_a` is of class `H^k_loc` is locally `H^k` off the nodal points. -/
theorem gwIsoFH_reg {f : S2 → E} (hf : f ∈ gwIsoFHG_dom β a 2)
    (hk : (gwIsoFH_equiv J hβ ha0 ha 2 ⟨f, hf⟩ : Form E (gwIsoT_surf ha0 ha)) ∈
      gwIsoFHS_forms J ha0 ha k) : f ∈ gwIsoFHG_dom β a k := by
  have h := gwIsoFHS_e0_mem hk
  refine gwIsoFHG_reg hβ ha0 ha hf fun x => ?_
  have e : (fun y : Sa => (gwIsoFH_equiv J hβ ha0 ha 2 ⟨f, hf⟩ :
      Form E (gwIsoT_surf ha0 ha)) y gwIsoFHS_e0) = fun y : Sa => gwIsoG_u β a f y :=
    funext fun y => gwIsoFH_equiv_e0 J hβ ha0 ha 2 ⟨f, hf⟩ y
  rw [← e]
  exact h x

/-- **Conversely**, a reading locally `H^k` off the nodal points has a hat-glued form of class
`H^k_loc`. -/
theorem gwIsoFH_reg_iff {f : S2 → E} (hf : f ∈ gwIsoFHG_dom β a 2) :
    (gwIsoFH_equiv J hβ ha0 ha 2 ⟨f, hf⟩ : Form E (gwIsoT_surf ha0 ha)) ∈
      gwIsoFHS_forms J ha0 ha k ↔ f ∈ gwIsoFHG_dom β a k := by
  refine ⟨gwIsoFH_reg J hβ ha0 ha hf, fun h => ?_⟩
  have e : (gwIsoFH_equiv J hβ ha0 ha 2 ⟨f, hf⟩ : Form E (gwIsoT_surf ha0 ha)) =
      (gwIsoFH_equiv J hβ ha0 ha k ⟨f, h⟩ : Form E (gwIsoT_surf ha0 ha)) := rfl
  rw [e]
  exact Submodule.coe_mem _

/-- **The spaces are not zero** for `E ≠ 0`: a constant `c ≠ 0` on `S_a` is the hat gluing of a
reading. -/
theorem gwIsoFH_exists_ne [Nontrivial E] :
    ∃ f : gwIsoFHG_dom (E := E) β a k, f ≠ 0 ∧ gwIsoFH_equiv J hβ ha0 ha k f ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  have hw : (fun _ : Sa => c) ∈ gwIsoFHS_H Sa E k := fun _ => sobInvAt_const sobInv_LE2 c _
  set f := (gwIsoFHG_equiv hβ ha0 ha k).symm ⟨_, hw⟩
  have hne : (⟨_, hw⟩ : gwIsoFHS_H Sa E k) ≠ 0 := fun h =>
    hc (congrFun (congrArg Subtype.val h) (gwIsoT_mark a))
  refine ⟨f, fun h => hne ?_, fun h => hne ?_⟩
  · rw [← (gwIsoFHG_equiv hβ ha0 ha k).apply_symm_apply ⟨_, hw⟩]
    change gwIsoFHG_equiv hβ ha0 ha k f = 0
    rw [h, map_zero]
  · rw [← (gwIsoFHG_equiv hβ ha0 ha k).apply_symm_apply ⟨_, hw⟩]
    change gwIsoFHG_equiv hβ ha0 ha k f = 0
    have := congrArg (gwIsoFHS_formEquiv J ha0 ha k) h
    rwa [map_zero, gwIsoFH_equiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at this

end Forms

/-! ## 2. Theorem 1.10 -/

section Len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "HB" => gwIsoLF_UC_hasClassUniformizers om S j hD hS hF hδ0 hδ hβ
local notation "H313" => gwIsoLTC_theorem_3_13 om S j hD hS hF hδ0 hδ hβ
local notation "HCS" => gwIsoLRed_csClosed om S j hD hS hF hδ0 hδ hβ
local notation "HPF" => gwIsoLRed_pointFinite om S j hD hS hF hδ0 hδ hβ
local notation "TT" => gwIsoLRed_T om S j hD hS hF hδ0 hδ hβ
local notation "H322" => gwIsoLRed_theorem_3_22 om S j hD hS hF hδ0 hδ hβ (TT)
local notation "H16" => gwIsoLRed_theorem_1_6_sc om S j hD hS hF hδ0 hδ hβ (TT)
local notation "SZ" => gwPolyfoldConstruction (HB) (H313) (HCS) (HPF) (H322) (H16)
local notation "DD" => gwIsoFT_data om J S j hD hS hF hδ0 hδ hβ

include hS hδ in
/-- **Memoir Theorem 1.10 for the self-node family with the bundle of the forms, and the forms on
`S_a` over `a ≠ 0`** (partial), for `E ≠ 0`:

1. the conclusion of `memoir_theorem_1_10_gwIsoLen`: the bundle `|P| : |W| → Z` for
   `gwIsoFT_data` carries a strong polyfold bundle structure over the polyfold structure of `Z`,
   independent of the covering family;
2. over `q = (0, v)` the fibre is all of `X₀`, the `(0,1)`-forms of class `(2, δ₀)` on the nodal
   sphere;
3. over `q = (a, v)` with `a ≠ 0`, the hat gluing `⊕̂_a` (cut-off `β`) is a linear bijection from
   the readings on `∂_s` of the forms in `ker ⊖̂_a`, locally `H²` off `±e₂`, onto the
   `(0,1)`-forms on the torus `S_a`, anti-linear for `J(0)` and locally `H²`; it carries the
   pull-back along `R` to the pull-back along `R_a`.

Statement 3 is about the forms, not about the block tuples of the fibre `L(q) = Π_a(X₀)`. -/
theorem memoir_theorem_1_10_gwIsoLen_onSa_partial [Nontrivial E] :
    (∃ (hZ : (SZ).IsZhou)
      (W : StrongPolyfoldBundle (gwIsoBun_V (gwIsoBunL_surj om S j hD hS hF hδ0 hδ hβ)
        (DD)).proj.orbitMap),
      W.polyfold = (SZ).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 (gwIsoBun_Fb (gwIsoBunL_surj om S j hD hS hF hδ0 hδ hβ)
          (DD) (SZ) (gwIsoBunL_mem om S j hD hS hF hδ0 hδ hβ))
          (gwIsoBunL_proposition_3_39 om S j hD hS hF hδ0 hδ hβ (DD))).BundleCoveringFamily,
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _
          (gwIsoLRed_locallyFaithful om S j hD hS hF hδ0 hδ hβ)) _ c) ∧
    (∀ q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O, q.down.1.1 = 0 → (DD).rep.L q = ⊤) ∧
    ∀ (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O) (ha0 : q.down.1.1 ≠ 0),
      ∃ e : gwIsoFHG_dom (E := E) β q.down.1.1 2 ≃ₗ[ℝ]
          gwIsoFHS_forms J ha0 (gwIsoKP_a1_half hF q.down.2.1) 2,
        (∀ f, (e f : Form E (gwIsoT_surf ha0 (gwIsoKP_a1_half hF q.down.2.1))) =
          gwIsoFHS_ofVal J ha0 (gwIsoKP_a1_half hF q.down.2.1)
            (fun x => gwIsoG_u β q.down.1.1 f.1 x)) ∧
        ∀ f, (e ⟨gwIsoFHG_act f.1,
            gwIsoFHG_act_mem hβ ha0 (gwIsoKP_a1_half hF q.down.2.1) f.2⟩ :
              Form E (gwIsoT_surf ha0 (gwIsoKP_a1_half hF q.down.2.1))) =
          (gwIsoT_Rn ha0 (gwIsoKP_a1_half hF q.down.2.1)).pullbackForm
            (e f : Form E (gwIsoT_surf ha0 (gwIsoKP_a1_half hF q.down.2.1))) :=
  ⟨memoir_theorem_1_10_gwIsoLen om J S j hD hS hF hδ0 hδ hβ,
    fun _ hq => gwIsoFT_rep_L_zero om J S j hD hS hF hδ0 hδ hβ hq,
    fun q ha0 => ⟨gwIsoFH_equiv J hβ ha0 (gwIsoKP_a1_half hF q.down.2.1) 2,
      gwIsoFH_equiv_val J hβ ha0 _ 2,
      gwIsoFH_equiv_act J hβ ha0 _ 2⟩⟩

end Len

/-! ## 3. The hypotheses can be met -/

section Witness

/-- **The hypotheses can be met**: `J` on `E = ℝ⁴` (`gwIsoFT_J_nonempty`); the atlas, `S`, `hS`,
`hF` and a parameter `0 < |a₀| < a₁` on every `E` (as in `gwIsoMix_witness`), the cut-off
`stdCutoff`; and then the readings in `ker ⊖̂_{a₀}` and the forms on `S_{a₀}` are not zero. -/
theorem gwIsoFH_witness :
    ∃ J : AlmostComplexStructure Euc4 Euc4,
    ∃ (A : SectionAtlas (E := Euc4) sphereNode (fun _ => (0 : Euc4))) (_ : gwIso_Sym A)
      (_ : Fin A.nn) (_ : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ) (ha0 : a₀ ≠ 0)
      (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      ∃ f : gwIsoFHG_dom (E := Euc4) stdCutoff a₀ 2, f ≠ 0 ∧
        gwIsoFH_equiv J isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF ha1) 2 f ≠ 0 := by
  obtain ⟨J⟩ := gwIsoFT_J_nonempty
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := Euc4) (fun _ => (0 : Euc4))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  have ha1 := gwIsoKP_a1_pos (A := A) hF
  set a : ℂ := ((gwIsoKP_a1 A hF / 2 : ℝ) : ℂ)
  have hna : ‖a‖ = gwIsoKP_a1 A hF / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlt : ‖a‖ < gwIsoKP_a1 A hF := by rw [hna]; linarith
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at hna; linarith
  exact ⟨J, A, S, j, hS, hF, a, ha0, hlt,
    gwIsoFH_exists_ne J isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF hlt) (k := 2)⟩

end Witness

end GWMemoir
