import GWMemoir.GwIsoFormCmpAThm
import GWMemoir.GwIsoFormCmpBThm

/-!
# Memoir Theorem 1.10 for the self-node: the fibre `L(q)` is the space of forms on `S_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10 (p. 9), §2.4
(the hat gluing `Φ̂_a = (⊕̂_a, ⊖̂_a)`, Theorem 2.50, pp. 49–52) and §3.1 (the fibre of p. 66, the
action of `R(z) = 1/z`, Definition 3.11), at the self-node of `sphereNode` along `u ≡ 0` into
`Q = E`, on an atlas with stereographic neck charts.

The fibre of the bundle of `memoir_theorem_1_10_gwIsoLen` over `q = (a, v)` is
`L(q) = Π_{ρ(a)}(X₀)`.  Over `a ≠ 0`:

* every vector of `L(q)` is represented by a regular form in `ker ⊖̂_a`
  (`gwIsoCmpA_exists_vec_L`), and this form is unique (**`gwIsoCmp_rep_unique`**);
* so `ξ ↦ (vector of ξ)` is a linear isomorphism `gwIsoCmpS_equivL` from the regular forms in
  `ker ⊖̂_a` onto `L(q)`, and composing its inverse with `gwIsoCmpB_toSaEquiv` gives the linear
  isomorphism **`gwIsoCmpS_equiv`** from `L(q)` onto the forms on `S_a`: a vector goes to `⊕̂_a`
  of the reading of its regular representative (`gwIsoCmpS_equiv_apply`);
* the pull-back along `R` keeps the regular forms in `ker ⊖̂_a` (`gwIsoCmpS_pull_mem_regA`), so
  the generator of `ℤ/2` keeps `L(q)` and `gwIsoCmpS_equiv` carries it to the pull-back along
  `R_a` (**`gwIsoCmpS_equiv_act`**).

**`memoir_theorem_1_10_gwIsoLen`** is restated with these facts as
**`memoir_theorem_1_10_gwIsoLen_onSa`**.  `gwIsoCmpS_witness`: the hypotheses can be met
(`gwIsoCmpB_witness`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace GWMemoir

open Neck BasicConstruction StrongBundle

/-! ## 1. Uniqueness of the regular representative, and the pull-back along `R` -/

section Unique

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The regular representative is unique**: two regular forms represented by the same block
tuple are equal (the difference is regular and represented by `0`). -/
theorem gwIsoCmp_rep_unique (hS : gwIso2_IsStd A) {ξ η : Form E sphereNode}
    (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono) (hη : η ∈ gwIsoCmp_reg J A δ h0 hmono)
    {v : (fibreBlocks A δ h0 hmono) 0} (hr : IsFormRep ξ v) (hr' : IsFormRep η v) : ξ = η := by
  have h := hr.sub hr'
  rw [sub_self] at h
  exact sub_eq_zero.1 (gwIsoCmpB_eq_zero_of_rep J hS (sub_mem hξ hη) h)

/-- The pull-back along `R` keeps the forms anti-linear off `±e₂` and `0` at `±e₂`. -/
lemma gwIsoCmpS_pull_mem_forms {ξ : Form E sphereNode} (hξ : ξ ∈ gwIsoCmp_forms J) :
    gwIsoFA_pull ξ ∈ gwIsoCmp_forms J := by
  refine ⟨gwIsoFA_isAntiOff_pull J hξ.1, ?_, ?_⟩
  · change (ξ (gwIso_R (pt 2))).comp _ = 0
    rw [gwIso_R_pt2, hξ.2.2]
    exact ContinuousLinearMap.zero_comp _
  · change (ξ (gwIso_R (-pt 2))).comp _ = 0
    rw [gwIso_R_neg_pt2, hξ.2.1]
    exact ContinuousLinearMap.zero_comp _

variable (A δ h0 hmono)
variable {β : ℝ → ℝ} {a : ℂ} (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

include hβ ha0 ha in
/-- **The pull-back along `R` keeps the regular forms in `ker ⊖̂_a`**: its reading
`-(ξ(∂_s) ∘ R)` lies in `ker ⊖̂_a`, and a form of `gwIsoCmp_forms` is the form of its reading. -/
theorem gwIsoCmpS_pull_mem_regA (hS : gwIso2_IsStd A)
    (ξ : gwIsoCmp_regA J A δ h0 hmono β a) :
    gwIsoFA_pull ξ.1 ∈ gwIsoCmp_regA J A δ h0 hmono β a := by
  have h := gwIsoCmpB_form_mem_regA J A δ h0 hmono hβ ha0 ha hS
    (gwIsoCmp_read_pull_mem J hβ ha0 ha ξ)
  rwa [gwIsoCmp_form_read J (gwIsoCmpS_pull_mem_forms J ξ.2.1.1)] at h

end Unique

/-! ## 2. The chosen representative -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : AlmostComplexStructure E E} {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The block tuple representing a regular form (unique by `IsFormRep.unique`). -/
def gwIsoCmpS_rep {ξ : Form E sphereNode} (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono) :
    (fibreBlocks A δ h0 hmono) 0 :=
  Classical.choose hξ.2.2.2

lemma gwIsoCmpS_rep_spec {ξ : Form E sphereNode} (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono) :
    IsFormRep ξ (gwIsoCmpS_rep hξ) :=
  Classical.choose_spec hξ.2.2.2

end Rep

/-! ## 3. The fibre `L(q)` and the forms on `S_a` -/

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
local notation "HA" => gwIsoKP_a1_half hF

/-- The generator of `ℤ/2`. -/
abbrev gwIsoCmpS_σ : GwIsoUG := ULift.up (Multiplicative.ofAdd 1)

include hδ in
/-- The regular forms in `ker ⊖̂_a` to `L(q)`, `ξ ↦ (vector of ξ)`, over `q = (a, v)`, `a ≠ 0`. -/
def gwIsoCmpS_toL (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O)
    (ha0 : q.down.1.1 ≠ 0) :
    gwIsoCmp_regA J A δ h0 hmono β q.down.1.1 →ₗ[ℝ] (DD).rep.L q where
  toFun ξ := ⟨gwIsoCmp_vec J S j hS hF hβ ξ.2.1 (gwIsoCmpS_rep_spec ξ.2.1),
    (gwIsoCmp_mem_L_iff om J S j hD hS hF hδ0 hδ hβ q ha0 ξ.2.1 _).2 ξ.2⟩
  map_add' ξ η := Subtype.ext (ULift.ext _ _ (Subtype.ext
    ((gwIsoCmpS_rep_spec (ξ + η).2.1).unique
      ((gwIsoCmpS_rep_spec ξ.2.1).add (gwIsoCmpS_rep_spec η.2.1)))))
  map_smul' c ξ := Subtype.ext (ULift.ext _ _ (Subtype.ext
    ((gwIsoCmpS_rep_spec (c • ξ).2.1).unique ((gwIsoCmpS_rep_spec ξ.2.1).smul c))))

lemma gwIsoCmpS_toL_val (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O) (ha0 : q.down.1.1 ≠ 0)
    (ξ : gwIsoCmp_regA J A δ h0 hmono β q.down.1.1) :
    ((gwIsoCmpS_toL om J S j hD hS hF hδ0 hδ hβ q ha0 ξ : (DD).rep.L q) :
      gwIsoFB_F (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)).down.1 = gwIsoCmpS_rep ξ.2.1 := rfl

theorem gwIsoCmpS_toL_injective (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O)
    (ha0 : q.down.1.1 ≠ 0) :
    Injective (gwIsoCmpS_toL om J S j hD hS hF hδ0 hδ hβ q ha0) := by
  intro ξ η h
  have hv : gwIsoCmpS_rep ξ.2.1 = gwIsoCmpS_rep η.2.1 := by
    rw [← gwIsoCmpS_toL_val om J S j hD hS hF hδ0 hδ hβ q ha0 ξ,
      ← gwIsoCmpS_toL_val om J S j hD hS hF hδ0 hδ hβ q ha0 η, h]
  have hr : IsFormRep η.1 (gwIsoCmpS_rep ξ.2.1) := by
    rw [hv]; exact gwIsoCmpS_rep_spec η.2.1
  exact Subtype.ext (gwIsoCmp_rep_unique J hS ξ.2.1 η.2.1 (gwIsoCmpS_rep_spec ξ.2.1) hr)

theorem gwIsoCmpS_toL_surjective (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O)
    (ha0 : q.down.1.1 ≠ 0) :
    Surjective (gwIsoCmpS_toL om J S j hD hS hF hδ0 hδ hβ q ha0) := by
  intro x
  obtain ⟨ξ, hξ, hr, hA, hvec⟩ :=
    gwIsoCmpA_exists_vec_L om J S j hD hS hF hδ0 hδ hβ q ha0 x.1 x.2
  refine ⟨⟨ξ, hA⟩, Subtype.ext ?_⟩
  rw [← hvec]
  exact ULift.ext _ _ (Subtype.ext ((gwIsoCmpS_rep_spec hA.1).unique hr))

/-- **The regular forms in `ker ⊖̂_a` and `L(q)`**: `ξ ↦ (vector of ξ)` is a linear isomorphism
onto `L(q)`, over `q = (a, v)`, `a ≠ 0`. -/
def gwIsoCmpS_equivL (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O)
    (ha0 : q.down.1.1 ≠ 0) :
    gwIsoCmp_regA J A δ h0 hmono β q.down.1.1 ≃ₗ[ℝ] (DD).rep.L q :=
  LinearEquiv.ofBijective (gwIsoCmpS_toL om J S j hD hS hF hδ0 hδ hβ q ha0)
    ⟨gwIsoCmpS_toL_injective om J S j hD hS hF hδ0 hδ hβ q ha0,
      gwIsoCmpS_toL_surjective om J S j hD hS hF hδ0 hδ hβ q ha0⟩

/-- **The fibre `L(q)` and the forms on `S_a`**: over `q = (a, v)`, `a ≠ 0`, the linear
isomorphism from `L(q)` onto the forms on `S_a` sending a vector to `⊕̂_a` of the reading of its
regular representative. -/
def gwIsoCmpS_equiv (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O)
    (ha0 : q.down.1.1 ≠ 0) :
    (DD).rep.L q ≃ₗ[ℝ] gwIsoFHS_forms J ha0 (HA q.down.2.1) 2 :=
  (gwIsoCmpS_equivL om J S j hD hS hF hδ0 hδ hβ q ha0).symm.trans
    (gwIsoCmpB_toSaEquiv J A δ h0 hmono hβ ha0 (HA q.down.2.1) hS)

/-- **`gwIsoCmpS_equiv` is `⊕̂_a` of the regular representative.** -/
theorem gwIsoCmpS_equiv_apply (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O)
    (ha0 : q.down.1.1 ≠ 0) (x : (DD).rep.L q)
    {ξ : Form E sphereNode} (hA : ξ ∈ gwIsoCmp_regA J A δ h0 hmono β q.down.1.1)
    (hr : IsFormRep ξ (x : gwIsoFB_F (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)).down.1) :
    gwIsoCmpS_equiv om J S j hD hS hF hδ0 hδ hβ q ha0 x =
      gwIsoCmp_toSa J A δ h0 hmono hβ ha0 (HA q.down.2.1) ⟨ξ, hA⟩ := by
  have e : (gwIsoCmpS_equivL om J S j hD hS hF hδ0 hδ hβ q ha0).symm x = ⟨ξ, hA⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (ULift.ext _ _ (Subtype.ext (hr.unique (gwIsoCmpS_rep_spec hA.1))))
  change gwIsoCmpB_toSaEquiv J A δ h0 hmono hβ ha0 (HA q.down.2.1) hS
    ((gwIsoCmpS_equivL om J S j hD hS hF hδ0 hδ hβ q ha0).symm x) = _
  rw [e]
  rfl

/-- The generator of `ℤ/2` acts on the tuples of `F` by the block operator `T`. -/
lemma gwIsoCmpS_act_val (x : gwIsoFB_F (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)) :
    ((DD).rep.act gwIsoCmpS_σ x).down.1 = gwIsoFA_Tlvl A S δ h0 hmono 0 x.down.1 := by
  have := gwIsoFA_actG_val J A S δ h0 hmono (gwIsoFD_formsDense J hF hS δ h0 hmono)
    (Multiplicative.ofAdd 1) 0 x.down
  rw [show Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 1 from rfl,
    if_neg gwIso_one_ne_zero] at this
  exact this

/-- **`gwIsoCmpS_equiv` is `ℤ/2`-equivariant**: the generator of `ℤ/2` keeps `L(q)`, and on it
`gwIsoCmpS_equiv` carries the action to the pull-back along `R_a` of the forms on `S_a`. -/
theorem gwIsoCmpS_equiv_act (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O)
    (ha0 : q.down.1.1 ≠ 0) (x : (DD).rep.L q) :
    ∃ hσ : (DD).rep.act gwIsoCmpS_σ x.1 ∈ (DD).rep.L q,
      (gwIsoCmpS_equiv om J S j hD hS hF hδ0 hδ hβ q ha0 ⟨_, hσ⟩ :
          Form E (gwIsoT_surf ha0 (HA q.down.2.1))) =
        (gwIsoT_Rn ha0 (HA q.down.2.1)).pullbackForm
          (gwIsoCmpS_equiv om J S j hD hS hF hδ0 hδ hβ q ha0 x :
            Form E (gwIsoT_surf ha0 (HA q.down.2.1))) := by
  obtain ⟨ξ, -, hr, hA, -⟩ :=
    gwIsoCmpA_exists_vec_L om J S j hD hS hF hδ0 hδ hβ q ha0 x.1 x.2
  have hpA := gwIsoCmpS_pull_mem_regA J A δ h0 hmono hβ ha0 (HA q.down.2.1) hS ⟨ξ, hA⟩
  have hrp : IsFormRep (gwIsoFA_pull ξ) ((DD).rep.act gwIsoCmpS_σ x.1).down.1 := by
    rw [gwIsoCmpS_act_val om J S j hD hS hF hδ0 hδ hβ x.1]
    exact gwIsoFA_isFormRep_pull hr
  have hσ : (DD).rep.act gwIsoCmpS_σ x.1 ∈ (DD).rep.L q :=
    (gwIsoCmp_mem_L_iff om J S j hD hS hF hδ0 hδ hβ q ha0 hpA.1 hrp).2 hpA
  refine ⟨hσ, ?_⟩
  rw [gwIsoCmpS_equiv_apply om J S j hD hS hF hδ0 hδ hβ q ha0 ⟨_, hσ⟩ hpA hrp,
    gwIsoCmpS_equiv_apply om J S j hD hS hF hδ0 hδ hβ q ha0 x hA hr]
  exact gwIsoCmp_toSa_pull J hβ ha0 (HA q.down.2.1) ⟨ξ, hA⟩

include hS hδ in
/-- **Memoir Theorem 1.10 for the self-node family, with the fibre `L(q)` identified with the
forms on `S_a`**, for `E ≠ 0`:

1. the conclusion of `memoir_theorem_1_10_gwIsoLen`: the bundle `|P| : |W| → Z` for
   `gwIsoFT_data` carries a strong polyfold bundle structure over the polyfold structure of `Z`,
   independent of the covering family;
2. over `q = (0, v)` the fibre `L(q)` is all of `X₀`;
3. over `q = (a, v)` with `a ≠ 0`, there is a linear isomorphism `e` from `L(q)` onto the
   `(0,1)`-forms on the torus `S_a` (anti-linear for `J(0)`, locally `H²`) such that:
   * every `x ∈ L(q)` is represented by a regular form `ξ` (`gwIsoCmp_reg`) in `ker ⊖̂_a`
     (`gwIsoCmp_regA`), and by no other regular form;
   * `e x = ⊕̂_a(ξ(∂_s))` for this representative `ξ`;
   * `e` is `ℤ/2`-equivariant: the generator keeps `L(q)`, and `e` carries it to the pull-back
     along `R_a`. -/
theorem memoir_theorem_1_10_gwIsoLen_onSa [Nontrivial E] :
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
      ∃ e : (DD).rep.L q ≃ₗ[ℝ] gwIsoFHS_forms J ha0 (HA q.down.2.1) 2,
        (∀ x : (DD).rep.L q, ∃ ξ ∈ gwIsoCmp_regA J A δ h0 hmono β q.down.1.1,
          IsFormRep ξ (x : gwIsoFB_F (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)).down.1 ∧
          ∀ η ∈ gwIsoCmp_reg J A δ h0 hmono,
            IsFormRep η (x : gwIsoFB_F (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)).down.1 →
              η = ξ) ∧
        (∀ (x : (DD).rep.L q) (ξ : Form E sphereNode)
          (hA : ξ ∈ gwIsoCmp_regA J A δ h0 hmono β q.down.1.1),
          IsFormRep ξ (x : gwIsoFB_F (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)).down.1 →
            e x = gwIsoCmp_toSa J A δ h0 hmono hβ ha0 (HA q.down.2.1) ⟨ξ, hA⟩) ∧
        ∀ x : (DD).rep.L q,
          ∃ hσ : (DD).rep.act gwIsoCmpS_σ x.1 ∈ (DD).rep.L q,
            (e ⟨_, hσ⟩ : Form E (gwIsoT_surf ha0 (HA q.down.2.1))) =
              (gwIsoT_Rn ha0 (HA q.down.2.1)).pullbackForm
                (e x : Form E (gwIsoT_surf ha0 (HA q.down.2.1))) := by
  refine ⟨memoir_theorem_1_10_gwIsoLen om J S j hD hS hF hδ0 hδ hβ,
    fun _ hq => gwIsoFT_rep_L_zero om J S j hD hS hF hδ0 hδ hβ hq,
    fun q ha0 => ⟨gwIsoCmpS_equiv om J S j hD hS hF hδ0 hδ hβ q ha0, fun x => ?_,
      fun x _ hA hr => gwIsoCmpS_equiv_apply om J S j hD hS hF hδ0 hδ hβ q ha0 x hA hr,
      gwIsoCmpS_equiv_act om J S j hD hS hF hδ0 hδ hβ q ha0⟩⟩
  obtain ⟨ξ, hξ, hr, hA, -⟩ :=
    gwIsoCmpA_exists_vec_L om J S j hD hS hF hδ0 hδ hβ q ha0 x.1 x.2
  exact ⟨ξ, hA, hr, fun η hη hr' => gwIsoCmp_rep_unique J hS hη hξ hr' hr⟩

end Len

/-! ## 4. The hypotheses can be met -/

/-- **The hypotheses can be met** (`gwIsoCmpB_witness`): `J` on `E = ℝ⁴`, an atlas with `S`,
`hS`, `hF`, a parameter `0 < |a₀| < a₁`, and then the regular forms in `ker ⊖̂_{a₀}` are not
zero, for every `δ`.  The atlas, `S`, `hS`, `hF` and `hD` are met on every `E`
(`gwIsoKW_exists_atlas`, `gwIsoKD_sectionsDense`). -/
theorem gwIsoCmpS_witness :
    ∃ J : AlmostComplexStructure Euc4 Euc4,
      ∃ (A : SectionAtlas (E := Euc4) sphereNode (fun _ => (0 : Euc4))) (_ : gwIso_Sym A)
        (_ : Fin A.nn) (_ : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ) (_ : a₀ ≠ 0)
        (_ : ‖a₀‖ < gwIsoKP_a1 A hF),
        ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ),
          gwIsoCmp_regA J A δ h0 hmono Neck.stdCutoff a₀ ≠ ⊥ :=
  gwIsoCmpB_witness

end GWMemoir
