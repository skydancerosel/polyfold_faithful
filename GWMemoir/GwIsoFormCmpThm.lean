import GWMemoir.GwIsoFormCmpAnti

/-!
# Memoir Theorem 1.10 for the self-node: the fibre `L(q)` and the forms on `S_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10 (p. 9), §2.4
(the hat gluing, Theorem 2.50, pp. 49–52) and §3.1 (the fibre of p. 66, the action of
`R(z) = 1/z`, Definition 3.11), at the self-node of `sphereNode` along `u ≡ 0` into `Q = E`.

The fibre of the bundle of `memoir_theorem_1_10_gwIsoLen` over `q = (a, v)` is
`L(q) = {v ∈ X₀ : Π_{ρ(a)} v = v}`, a space of block tuples.  The hat gluing of
`GWMemoir.GwIsoFormHatThm` (`gwIsoFH_equiv`) starts from the readings `f = ξ(∂_s)` of forms in
`ker ⊖̂_a`.  This file connects the two on the forms whose reading is regular:

* `gwIsoCmp_reg`: the `(0,1)`-forms on `S²` along `u ≡ 0`, `0` at `±e₂`, whose reading on `∂_s`
  is continuous and locally `H²` off `±e₂` and which are represented by a block tuple;
  `gwIsoCmp_regA`: those whose reading lies in `ker ⊖̂_a` (`gwIsoFHG_dom`).
* **`gwIsoCmp_proj_iff`**: for `ξ ∈ gwIsoCmp_reg` represented by `v` and `0 < |a| < a₁`,
  `Π_{ρ(a)} v = v` if and only if `ξ ∈ gwIsoCmp_regA` (by `gwIsoCmp_anti_iff`).
* **`gwIsoCmp_toSa`**: the linear map `ξ ↦ ⊕̂_a(ξ(∂_s))` from `gwIsoCmp_regA` to the forms on
  `S_a`; it is injective (`gwIsoCmp_toSa_injective`) and carries the pull-back along `R` to the
  pull-back along `R_a` (`gwIsoCmp_toSa_pull`).
* **`memoir_theorem_1_10_gwIsoLen_onSaL_partial`**: the conclusion of
  `memoir_theorem_1_10_gwIsoLen`; over `a = 0` the fibre is all of `X₀`; over `a ≠ 0` a regular
  form lies in `L(q)` (through its representative) exactly when its reading lies in `ker ⊖̂_a`, and
  on these forms `⊕̂_a` is an injective, `ℤ/2`-equivariant linear map to the forms on `S_a`.
* `gwIsoCmp_witness`: the hypotheses can be met (`gwIsoFH_witness`).

## Scope

The statement covers the vectors of `L(q)` represented by a form in `gwIsoCmp_reg`.  That every
vector of `L(q)` is of this kind (a form whose reading is continuous and locally `H²` off `±e₂`),
and that every reading in `gwIsoFHG_dom` comes from a form represented in the blocks, is not
formalized here; together they would make `gwIsoCmp_toSa` a bijection from `L(q)` onto the forms
on `S_a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace GWMemoir

open Neck BasicConstruction StrongBundle

/-! ## 1. The regular forms -/

section Reg

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E)))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The regular forms**: the `(0,1)`-forms on `S²` along `u ≡ 0` (anti-linear for `J(0)` off
`±e₂`, `0` at `±e₂`) whose reading on `∂_s` is continuous and locally `H²` off `±e₂`, and which
are represented by a block tuple. -/
def gwIsoCmp_reg : Submodule ℝ (Form E sphereNode) where
  carrier := {ξ | ξ ∈ gwIsoCmp_forms J ∧
    (∀ y, ¬ gwIsoCmp_nd y → ContinuousAt (gwIsoCmp_read ξ) y) ∧
    (∀ y, y ≠ pt 2 → y ≠ -pt 2 → SobInvHloc 2 (gwIsoCmp_read ξ) y) ∧
    ∃ v : (fibreBlocks A δ h0 hmono) 0, IsFormRep ξ v}
  zero_mem' := by
    refine ⟨(gwIsoCmp_forms J).zero_mem, fun y _ => ?_, fun y _ _ => ?_, 0, isFormRep_zero⟩
    · have e : gwIsoCmp_read (0 : Form E sphereNode) = 0 := by
        simpa using gwIsoCmp_read_smul (0 : ℝ) (0 : Form E sphereNode)
      rw [e]; exact continuousAt_const
    · have e : gwIsoCmp_read (0 : Form E sphereNode) = 0 := by
        simpa using gwIsoCmp_read_smul (0 : ℝ) (0 : Form E sphereNode)
      rw [e]; exact sobInvAt_const sobInv_LE2 (0 : E) _
  add_mem' := by
    rintro ξ η ⟨h1, h2, h3, v, hv⟩ ⟨h1', h2', h3', w, hw⟩
    refine ⟨(gwIsoCmp_forms J).add_mem h1 h1', fun y hy => ?_, fun y hy hn => ?_, v + w,
      hv.add hw⟩
    · rw [gwIsoCmp_read_add]; exact (h2 y hy).add (h2' y hy)
    · rw [gwIsoCmp_read_add]; exact (h3 y hy hn).add (h3' y hy hn)
  smul_mem' := by
    rintro c ξ ⟨h1, h2, h3, v, hv⟩
    refine ⟨(gwIsoCmp_forms J).smul_mem c h1, fun y hy => ?_, fun y hy hn => ?_, c • v,
      hv.smul c⟩
    · rw [gwIsoCmp_read_smul]; exact (h2 y hy).const_smul c
    · rw [gwIsoCmp_read_smul]
      exact (h3 y hy hn).smul (h := fun _ => c) (Eventually.of_forall fun _ => contDiffAt_const)

variable (β : ℝ → ℝ) (a : ℂ)

/-- **The regular forms in `ker ⊖̂_a`**: those whose reading lies in `gwIsoFHG_dom β a 2`. -/
def gwIsoCmp_regA : Submodule ℝ (Form E sphereNode) where
  carrier := {ξ | ξ ∈ gwIsoCmp_reg J A δ h0 hmono ∧ gwIsoCmp_read ξ ∈ gwIsoFHG_dom β a 2}
  zero_mem' := by
    refine ⟨(gwIsoCmp_reg J A δ h0 hmono).zero_mem, ?_⟩
    have e : gwIsoCmp_read (0 : Form E sphereNode) = 0 := by
      simpa using gwIsoCmp_read_smul (0 : ℝ) (0 : Form E sphereNode)
    rw [e]; exact (gwIsoFHG_dom β a 2).zero_mem
  add_mem' := by
    rintro ξ η ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨(gwIsoCmp_reg J A δ h0 hmono).add_mem h1 h1', ?_⟩
    rw [gwIsoCmp_read_add]; exact (gwIsoFHG_dom β a 2).add_mem h2 h2'
  smul_mem' := by
    rintro c ξ ⟨h1, h2⟩
    refine ⟨(gwIsoCmp_reg J A δ h0 hmono).smul_mem c h1, ?_⟩
    rw [gwIsoCmp_read_smul]; exact (gwIsoFHG_dom β a 2).smul_mem c h2

variable {J A δ h0 hmono β a}

lemma gwIsoCmp_regA_le : gwIsoCmp_regA J A δ h0 hmono β a ≤ gwIsoCmp_reg J A δ h0 hmono :=
  fun _ h => h.1

/-- **A regular form is in `ker ⊖̂_a` when its reading satisfies `GwIsoFHGAnti`.** -/
lemma gwIsoCmp_mem_regA_iff {ξ : Form E sphereNode} (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono) :
    ξ ∈ gwIsoCmp_regA J A δ h0 hmono β a ↔ GwIsoFHGAnti β a (gwIsoCmp_read ξ) :=
  ⟨fun h => h.2.2.2.2, fun h => ⟨hξ, gwIsoCmp_read_pt2 ξ, gwIsoCmp_read_neg2 ξ, hξ.2.2.1, h⟩⟩

/-- The representative of a regular form lies in the fibre `X₀`. -/
lemma gwIsoCmp_mem_fibreSpace {ξ : Form E sphereNode} (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono)
    {v : (fibreBlocks A δ h0 hmono) 0} (hr : IsFormRep ξ v) :
    v ∈ fibreSpace J A δ h0 hmono :=
  formsSub_le J A δ h0 hmono ⟨ξ, hξ.1.1, hr⟩

end Reg

/-! ## 2. The projection `Π_{ρ(a)}` on the regular forms -/

section Proj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : AlmostComplexStructure E E} {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) {β : ℝ → ℝ} (hβ : IsCutoff β)

include hS hβ in
/-- **`Π_{ρ(a)} v = v` exactly on the regular forms in `ker ⊖̂_a`**: for `0 < |a| < a₁` and `v`
representing a regular form `ξ`, `Π_{ρ(a)} v = v` for the projection of the fibre if and only
if the reading of `ξ` lies in `ker ⊖̂_a`. -/
theorem gwIsoCmp_proj_iff {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < gwIsoKP_a1 A hF)
    {ξ : Form E sphereNode} (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono)
    {v : (fibreBlocks A δ h0 hmono) 0} (hr : IsFormRep ξ v) :
    gwIsoFI_projB S j δ h0 hmono hβ hF 0 (gwIsoLen_rho a) v = v ↔
      ξ ∈ gwIsoCmp_regA J A δ h0 hmono β a := by
  have ha2 : ‖a‖ < 1 / 2 := gwIsoKP_a1_half hF ha
  have hb := gwIsoLen_rho_ne ha0
  have hb2 : ‖gwIsoLen_rho a‖ < 1 / 2 := (gwIsoLen_norm_rho_le a).trans_lt ha2
  rw [gwIsoCmp_mem_regA_iff hξ,
    ← gwIsoCmp_anti_iff S j hβ ha0 ha2 hb hb2 hS hr hξ.2.1]
  constructor
  · intro h k
    have := gwIsoFI_anti_projB S j hβ hF hb hb2 (gwIsoFI_len_rho hF ha0 ha) v k
    rwa [h] at this
  · exact gwIsoFI_projB_of_anti S j hβ hF hb hb2 v

end Proj

/-! ## 3. The hat gluing on the regular forms -/

section ToSa

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}
  (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

variable (A δ h0 hmono) in
/-- **The hat gluing on the regular forms in `ker ⊖̂_a`**: `ξ ↦ ⊕̂_a(ξ(∂_s))`, a form on
`S_a`. -/
def gwIsoCmp_toSa : gwIsoCmp_regA J A δ h0 hmono β a →ₗ[ℝ] gwIsoFHS_forms J ha0 ha 2 :=
  (gwIsoFH_equiv J hβ ha0 ha 2).toLinearMap ∘ₗ
    { toFun := fun ξ => ⟨gwIsoCmp_read ξ.1, ξ.2.2⟩
      map_add' := fun ξ η => Subtype.ext (gwIsoCmp_read_add ξ.1 η.1)
      map_smul' := fun c ξ => Subtype.ext (gwIsoCmp_read_smul c ξ.1) }

theorem gwIsoCmp_toSa_apply (ξ : gwIsoCmp_regA J A δ h0 hmono β a) :
    gwIsoCmp_toSa J A δ h0 hmono hβ ha0 ha ξ =
      gwIsoFH_equiv J hβ ha0 ha 2 ⟨gwIsoCmp_read ξ.1, ξ.2.2⟩ := rfl

/-- **`⊕̂_a` is injective on the regular forms**: a form in `gwIsoCmp_forms` is determined by
its reading. -/
theorem gwIsoCmp_toSa_injective : Injective (gwIsoCmp_toSa J A δ h0 hmono hβ ha0 ha) := by
  intro ξ η h
  have h1 := (gwIsoFH_equiv J hβ ha0 ha 2).injective h
  have h1' : gwIsoCmp_read ξ.1 = gwIsoCmp_read η.1 := congrArg Subtype.val h1
  have h2 : gwIsoCmp_readEquiv J ⟨ξ.1, ξ.2.1.1⟩ = gwIsoCmp_readEquiv J ⟨η.1, η.2.1.1⟩ :=
    Subtype.ext h1'
  have h3 := (gwIsoCmp_readEquiv J).injective h2
  have h4 : ξ.1 = η.1 := Subtype.mk.inj h3
  exact Subtype.ext h4

include hβ ha0 ha in
lemma gwIsoCmp_read_pull_mem (ξ : gwIsoCmp_regA J A δ h0 hmono β a) :
    gwIsoCmp_read (gwIsoFA_pull ξ.1) ∈ gwIsoFHG_dom β a 2 := by
  rw [gwIsoCmp_read_pull]
  exact gwIsoFHG_act_mem hβ ha0 ha ξ.2.2

/-- **`⊕̂_a` is `ℤ/2`-equivariant on the regular forms**: the reading of the pull-back along `R`
goes to the pull-back along `R_a` of the form on `S_a`. -/
theorem gwIsoCmp_toSa_pull (ξ : gwIsoCmp_regA J A δ h0 hmono β a) :
    (gwIsoFH_equiv J hβ ha0 ha 2 ⟨gwIsoCmp_read (gwIsoFA_pull ξ.1),
        gwIsoCmp_read_pull_mem J hβ ha0 ha ξ⟩ : Form E (gwIsoT_surf ha0 ha)) =
      (gwIsoT_Rn ha0 ha).pullbackForm
        (gwIsoCmp_toSa J A δ h0 hmono hβ ha0 ha ξ : Form E (gwIsoT_surf ha0 ha)) := by
  have e : (⟨gwIsoCmp_read (gwIsoFA_pull ξ.1), gwIsoCmp_read_pull_mem J hβ ha0 ha ξ⟩ :
      gwIsoFHG_dom (E := E) β a 2) =
      ⟨gwIsoFHG_act (gwIsoCmp_read ξ.1), gwIsoFHG_act_mem hβ ha0 ha ξ.2.2⟩ :=
    Subtype.ext (gwIsoCmp_read_pull ξ.1)
  rw [e, gwIsoCmp_toSa_apply]
  exact gwIsoFH_equiv_act J hβ ha0 ha 2 ⟨gwIsoCmp_read ξ.1, ξ.2.2⟩

end ToSa

/-! ## 4. Theorem 1.10 -/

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
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ
local notation "XF" => fibreSc J A δ h0 hmono (gwIsoFD_formsDense J hF hS δ h0 hmono)

/-- The vector of the fibre `X₀` represented by a regular form. -/
def gwIsoCmp_vec {ξ : Form E sphereNode} (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono)
    {v : (fibreBlocks A δ h0 hmono) 0} (hr : IsFormRep ξ v) : gwIsoFB_F (FAM) :=
  ULift.up (⟨v, gwIsoCmp_mem_fibreSpace hξ hr⟩ : XF 0)

/-- **The fibre `L(q)` on the regular forms**: for `q = (a, v)` with `a ≠ 0`, the vector
represented by a regular form `ξ` lies in `L(q)` if and only if the reading of `ξ` lies in
`ker ⊖̂_a`. -/
theorem gwIsoCmp_mem_L_iff (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O)
    (ha0 : q.down.1.1 ≠ 0) {ξ : Form E sphereNode} (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono)
    {v : (fibreBlocks A δ h0 hmono) 0} (hr : IsFormRep ξ v) :
    gwIsoCmp_vec J S j hS hF hβ hξ hr ∈ (DD).rep.L q ↔
      ξ ∈ gwIsoCmp_regA J A δ h0 hmono β q.down.1.1 := by
  rw [← gwIsoCmp_proj_iff S j hS hF hβ ha0 q.down.2.1 hξ hr]
  change (gwIsoCmp_vec J S j hS hF hβ hξ hr).down ∈ gwIsoFB_L (FAM) q.down.1.1 ↔ _
  rw [gwIsoFB_mem_L]
  exact Subtype.ext_iff

include hS hδ in
/-- **Memoir Theorem 1.10 for the self-node family, with the fibre `L(q)` compared with the
forms on `S_a`** (partial), for `E ≠ 0`:

1. the conclusion of `memoir_theorem_1_10_gwIsoLen`: the bundle `|P| : |W| → Z` for
   `gwIsoFT_data` carries a strong polyfold bundle structure over the polyfold structure of `Z`,
   independent of the covering family;
2. over `q = (0, v)` the fibre `L(q)` is all of `X₀`;
3. over `q = (a, v)` with `a ≠ 0`, the vector of `X₀` represented by a regular form `ξ`
   (`gwIsoCmp_reg`) lies in `L(q)` if and only if the reading `ξ(∂_s)` lies in `ker ⊖̂_a`
   (`gwIsoFHG_dom`, the domain of `gwIsoFH_equiv`);
4. on these forms, `ξ ↦ ⊕̂_a(ξ(∂_s))` is an injective linear map to the `(0,1)`-forms on the
   torus `S_a`, anti-linear for `J(0)` and locally `H²`, and it carries the pull-back along `R`
   to the pull-back along `R_a`.

Statements 3 and 4 cover the vectors of `L(q)` that are represented by a regular form. -/
theorem memoir_theorem_1_10_gwIsoLen_onSaL_partial [Nontrivial E] :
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
    (∀ (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O), q.down.1.1 ≠ 0 →
      ∀ (ξ : Form E sphereNode) (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono)
        (v : (fibreBlocks A δ h0 hmono) 0) (hr : IsFormRep ξ v),
        gwIsoCmp_vec J S j hS hF hβ hξ hr ∈ (DD).rep.L q ↔
          ξ ∈ gwIsoCmp_regA J A δ h0 hmono β q.down.1.1) ∧
    ∀ (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O) (ha0 : q.down.1.1 ≠ 0),
      Injective (gwIsoCmp_toSa J A δ h0 hmono hβ ha0 (gwIsoKP_a1_half hF q.down.2.1)) ∧
      (∀ ξ, gwIsoCmp_toSa J A δ h0 hmono hβ ha0 (gwIsoKP_a1_half hF q.down.2.1) ξ =
        gwIsoFH_equiv J hβ ha0 (gwIsoKP_a1_half hF q.down.2.1) 2 ⟨gwIsoCmp_read ξ.1, ξ.2.2⟩) ∧
      ∀ ξ, (gwIsoFH_equiv J hβ ha0 (gwIsoKP_a1_half hF q.down.2.1) 2
          ⟨gwIsoCmp_read (gwIsoFA_pull ξ.1),
            gwIsoCmp_read_pull_mem J hβ ha0 (gwIsoKP_a1_half hF q.down.2.1) ξ⟩ :
            Form E (gwIsoT_surf ha0 (gwIsoKP_a1_half hF q.down.2.1))) =
        (gwIsoT_Rn ha0 (gwIsoKP_a1_half hF q.down.2.1)).pullbackForm
          (gwIsoCmp_toSa J A δ h0 hmono hβ ha0 (gwIsoKP_a1_half hF q.down.2.1) ξ :
            Form E (gwIsoT_surf ha0 (gwIsoKP_a1_half hF q.down.2.1))) :=
  ⟨memoir_theorem_1_10_gwIsoLen om J S j hD hS hF hδ0 hδ hβ,
    fun _ hq => gwIsoFT_rep_L_zero om J S j hD hS hF hδ0 hδ hβ hq,
    fun q ha0 _ hξ _ hr => gwIsoCmp_mem_L_iff om J S j hD hS hF hδ0 hδ hβ q ha0 hξ hr,
    fun _ ha0 => ⟨gwIsoCmp_toSa_injective J hβ ha0 _,
      gwIsoCmp_toSa_apply J hβ ha0 _,
      gwIsoCmp_toSa_pull J hβ ha0 _⟩⟩

end Len

/-! ## 5. The hypotheses can be met -/

/-- **The hypotheses can be met** (`gwIsoFH_witness`): `J` on `E = ℝ⁴`, an atlas with `S`, `hS`,
`hF`, a parameter `0 < |a₀| < a₁` and the cut-off `stdCutoff`; and then the readings in
`ker ⊖̂_{a₀}` and the forms on `S_{a₀}` are not zero.  The space of regular forms contains `0`
for every atlas. -/
theorem gwIsoCmp_witness :
    (∃ J : AlmostComplexStructure Euc4 Euc4,
      ∃ (A : SectionAtlas (E := Euc4) sphereNode (fun _ => (0 : Euc4))) (_ : gwIso_Sym A)
        (_ : Fin A.nn) (_ : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ) (ha0 : a₀ ≠ 0)
        (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
        ∃ f : gwIsoFHG_dom (E := Euc4) stdCutoff a₀ 2, f ≠ 0 ∧
          gwIsoFH_equiv J isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF ha1) 2 f ≠ 0) :=
  gwIsoFH_witness

end GWMemoir
