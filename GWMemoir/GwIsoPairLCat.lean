import GWMemoir.GwIsoPairCat
import GWMemoir.GwIsoPairLTrans
import GWMemoir.GwIsoLenFaith

/-!
# `Ψ = gwIsoLF_unif` and `Ψ' = gwIsoO_unif` on one category, and their transition sets

The constructions of `GWMemoir.GwIsoPairCat` for the uniformizer `Ψ` over the core at the
length (`gwIsoLF_unif`) and the uniformizer `Ψ' = gwIsoO_unif` at the glued torus `S_{a₀}`
(`GWMemoir.GwIsoIsoUnif`).

* `gwIsoPb_cat`, `gwIsoPb_PsiF`, `gwIsoPb_PsiO`, **`gwIsoPb_PsiF_ne_PsiO`**, `gwIsoPb_UC`.
* **`gwIsoPb_transSet_FF`**, **`gwIsoPb_transSet_OO`**, **`gwIsoPb_transSet_FO`**,
  **`gwIsoPb_transSet_OF`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 3. The category of the maps `Ψ(a, v)` and `Ψ'(b, w)` -/

section Cat

/-- `sphereNode` is not isomorphic to `(S_a, j_P)`: it has a nodal pair. -/
lemma gwIsoPb_no_iso_SO {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {P : GwIsoTP}
    (f : sphereNode.Iso (gwIsoO_surf ha0 ha P)) : False := by
  have hne : sphereNode.nodes.Nonempty := ⟨s(pt 2, -pt 2), rfl⟩
  have hi := hne.image (Sym2.map f.φ)
  rw [f.nodes] at hi
  exact hi.ne_empty rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "PF" => gwIsoLF_Psi om S j hD hS hF hδ0 hδ hβ
local notation "PO" => gwIsoIU_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "ACT" => gwIso_actG A S δ h0 hmono

/-- The objects: the maps `Ψ(a, v)` and `Ψ'(b, w)`. -/
def gwIsoPb_Ob : Set (StableMap om 1 3 (δ 0)) :=
  gwIsoLF_Ob om S j hD hS hF hδ0 hδ hβ ∪ gwIsoIU_Ob om S j hD hS hF hδ0 hβ ha0 ha1

lemma gwIsoPb_Ob_finite : ∀ α ∈ gwIsoPb_Ob om S j hD hS hF hδ0 hδ hβ ha0 ha1,
    ∀ β ∈ gwIsoPb_Ob om S j hD hS hF hδ0 hδ hβ ha0 ha1, Finite (StableMap.Iso α β) := by
  rintro α - β (⟨q, rfl⟩ | ⟨q', rfl⟩)
  · exact gwIsoPa_finite_iso (gwIsoLF_finite_dom om S j hD hS hF hδ0 hδ hβ q q)
  · exact gwIsoPa_finite_iso (gwIsoO_dom_finite ha0 (gwIsoKP_a1_half hF ha1) q'.2.1 q'.2.1)

/-- **The full subcategory of the stable maps `Ψ(a, v)` and `Ψ'(b, w)`.** -/
abbrev gwIsoPb_cat : GroupoidalCategory.{1} :=
  gwSub (gwIsoPb_Ob om S j hD hS hF hδ0 hδ hβ ha0 ha1)
    (gwIsoPb_Ob_finite om S j hD hS hF hδ0 hδ hβ ha0 ha1)

local notation "CP" => gwIsoPb_cat om S j hD hS hF hδ0 hδ hβ ha0 ha1

/-- **`Ψ` on `gwIsoPb_cat`.** -/
def gwIsoPb_PsiF : (CP).Uniformizer :=
  gwIsoPa_liftU subset_union_left (gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ)

/-- **`Ψ'` on `gwIsoPb_cat`.** -/
def gwIsoPb_PsiO : (CP).Uniformizer :=
  gwIsoPa_liftU subset_union_right (gwIsoO_unif om S j hD hS hF hδ0 hβ ha0 ha1)

local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1

lemma gwIsoPb_PsiF_obj (x : (ΨF).O) : ((ΨF).obj x).1 = PF x.down := rfl

lemma gwIsoPb_PsiO_obj (x : (ΨO).O) : ((ΨO).obj x).1 = PO x.down := rfl

lemma gwIsoPb_PsiF_mor (g : (ΨF).G) (x : (ΨF).O) :
    ((ΨF).mor (g, x)).1 = gwIsoLF_morG om S j hD hS hF hδ0 hδ hβ g.down x.down := rfl

lemma gwIsoPb_PsiO_mor (g : (ΨO).G) (x : (ΨO).O) :
    ((ΨO).mor (g, x)).1 = gwIsoIU_morG om S j hD hS hF hδ0 hβ ha0 ha1 g.down x.down := rfl

/-- **`Ψ ≠ Ψ'`**: `Ψ(0, 0)` lies on `sphereNode`, which is no domain of `Ψ'`. -/
theorem gwIsoPb_PsiF_ne_PsiO : ΨF ≠ ΨO := by
  have key : ∀ U : (CP).Uniformizer, U = ΨO →
      (∃ x : U.O, (U.obj x).1 = PF (gwIsoLF_o0 S j hD hF hδ0 hβ)) → False := by
    rintro U rfl ⟨q', e⟩
    change PO q'.down = PF (gwIsoLF_o0 S j hD hF hδ0 hβ) at e
    rw [gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ rfl] at e
    obtain ⟨f⟩ := gwIsoF_iso_of_eq (congrArg StableMap.dom e)
    exact gwIsoPb_no_iso_SO f.symm
  intro h
  exact key _ h ⟨gwIsoLF_zero S j hD hF hδ0 hβ, rfl⟩

/-- **The uniformizer construction** `F(α) = {Ψ_i ∈ {Ψ, Ψ'} : Ψ_i is at α}` on `gwIsoPb_cat`. -/
def gwIsoPb_UC : (CP).UniformizerConstruction where
  F α := {U | (U = ΨF ∨ U = ΨO) ∧ U.IsAt α}
  isAt _ _ h := h.2

local notation "UP" => gwIsoPb_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1

/-- Every object of `gwIsoPb_cat` has a uniformizer in `F`. -/
theorem gwIsoPb_UC_hasUniformizers : (UP).HasUniformizers := by
  rintro ⟨α, (⟨q, rfl⟩ | ⟨q', rfl⟩)⟩
  · exact ⟨ΨF, Or.inl rfl, ULift.up q, rfl⟩
  · exact ⟨ΨO, Or.inr rfl, ULift.up q', rfl⟩

theorem gwIsoPb_UC_hasClassUniformizers : (UP).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers
    (gwIsoPb_UC_hasUniformizers om S j hD hS hF hδ0 hδ hβ ha0 ha1)

/-- The members of `F` are `Ψ` and `Ψ'`. -/
lemma gwIsoPb_unif_cases (U : (UP).Unif) : U.1 = ΨF ∨ U.1 = ΨO := by
  obtain ⟨U, α, hU, -⟩ := U
  exact hU

/-- `Ψ` as a member of `F`. -/
def gwIsoPb_unifF : (UP).Unif :=
  ⟨ΨF, (ΨF).obj (gwIsoLF_zero S j hD hF hδ0 hβ), Or.inl rfl, _, rfl⟩

/-- `Ψ'` as a member of `F`. -/
def gwIsoPb_unifO : (UP).Unif :=
  ⟨ΨO, (ΨO).obj (ULift.up (gwIsoIU_o0 S j hD hF hδ0 hβ ha1)), Or.inr rfl, _, rfl⟩

end Cat

/-! ## 4. The four transition sets -/

section Sets

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "PF" => gwIsoLF_Psi om S j hD hS hF hδ0 hδ hβ
local notation "PO" => gwIsoIU_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ACT" => gwIso_actG A S δ h0 hmono
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1

/-- **`M(Ψ, Ψ)`**: the union of the graphs of `q ↦ q` and `q ↦ σ ∗ q`. -/
theorem gwIsoPb_transSet_FF :
    {p : (ΨF).O × (ΨF).O | ∃ h : (ΨF).Trans (ΨF), h.src = p.1 ∧ h.tgt = p.2} =
      {p | ∃ g : (ΨF).G, p.2 = g • p.1} :=
  gwIsoPa_transSet_self _

/-- **`M(Ψ', Ψ')`**: the union of the graphs of `(b, w) ↦ (b, w)` and `(b, w) ↦ (b, R w)`. -/
theorem gwIsoPb_transSet_OO :
    {p : (ΨO).O × (ΨO).O | ∃ h : (ΨO).Trans (ΨO), h.src = p.1 ∧ h.tgt = p.2} =
      {p | ∃ g : (ΨO).G, p.2 = g • p.1} :=
  gwIsoPa_transSet_self _

/-- The source point of an element of `M(Ψ, Ψ')` has `a ≠ 0`. -/
lemma gwIsoPb_FO_ne (q : (ΨF).O) (q' : (ΨO).O)
    (f : StableMap.Iso ((ΨF).obj q).1 ((ΨO).obj q').1) : q.down.1.1 ≠ 0 := by
  intro h
  have e : ((ΨF).obj q).1 = gwIsoU_obj om hD hS hF hδ0 hδ q.down.1.2 :=
    gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ h
  rw [e] at f
  exact gwIsoPb_no_iso_SO f.φ

/-- **`M(Ψ, Ψ')`**: the pairs `((a, v), (b, w))` with `0 < |a|`, `a ∈ W`, `(a, v) ∈ D` and
`(b, w) = (τ̃(a) - τ₀, w(a, v))` or `(τ̃(a) - τ₀, R w(a, v))`. -/
theorem gwIsoPb_transSet_FO :
    {p : (ΨF).O × (ΨO).O | ∃ h : (ΨF).Trans (ΨO), h.src = p.1 ∧ h.tgt = p.2} =
      {p | p.1.down.1.1 ≠ 0 ∧ p.1.down.1.1 ∈ gwIsoPa_W a₀ ∧
        p.1.down.1 ∈ gwIsoPb_D S j hD hF hβ ha0 ha1 ∧
        (p.2.down.1 = gwIsoPb_tmap S j hD hF hβ ha0 ha1 p.1.down.1 ∨
          p.2.down.1 = Prod.map id (ACT (Multiplicative.ofAdd 1) 0)
            (gwIsoPb_tmap S j hD hF hβ ha0 ha1 p.1.down.1))} := by
  ext ⟨q, q'⟩
  rw [mem_ofPred_eq, gwIsoPa_trans_exists_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨f⟩
    have hne := gwIsoPb_FO_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1 q q' f
    have e : ((ΨF).obj q).1 = gwIsoG_obj om hD hS hβ hne
        (gwIsoLG_core_lt S j hD hF hδ0 hβ q.down.2) q.down.1.2 :=
      gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ hne
    rw [e] at f
    exact ⟨hne, (gwIsoPb_trans_graph' om S j hD hS hF hδ0 hβ ha0 ha1 hne _ _ q'.down).1 ⟨f⟩⟩
  · rintro ⟨hne, hr⟩
    have e : ((ΨF).obj q).1 = gwIsoG_obj om hD hS hβ hne
        (gwIsoLG_core_lt S j hD hF hδ0 hβ q.down.2) q.down.1.2 :=
      gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ hne
    rw [e]
    exact (gwIsoPb_trans_graph' om S j hD hS hF hδ0 hβ ha0 ha1 hne _ _ q'.down).2 hr

/-- **`M(Ψ', Ψ)`** is the set of reversed pairs of `M(Ψ, Ψ')`. -/
theorem gwIsoPb_transSet_OF :
    {p : (ΨO).O × (ΨF).O | ∃ h : (ΨO).Trans (ΨF), h.src = p.1 ∧ h.tgt = p.2} =
      Prod.swap ⁻¹'
        {p : (ΨF).O × (ΨO).O | ∃ h : (ΨF).Trans (ΨO), h.src = p.1 ∧ h.tgt = p.2} := by
  ext ⟨q', q⟩
  simp only [mem_ofPred_eq, mem_preimage, Prod.swap_prod_mk]
  constructor
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨h.inv, rfl, rfl⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨h.inv, rfl, rfl⟩

end Sets

end GWMemoir
