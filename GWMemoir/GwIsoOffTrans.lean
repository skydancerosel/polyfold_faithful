import GWMemoir.GwIsoOffUnif
import GWMemoir.GwIsoFullFaith

/-!
# The transitions between `Ψ` and `Ψ'` near the glued torus `S_{a₀}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.11 and
Theorem 3.13 (pp. 68–70), for the two uniformizers near the self-node of `sphereNode`: `Ψ` over
the full core (`gwIsoF_Psi`, `(a, v) ↦ (S_a, ⊕_a η_v)`) and `Ψ'` at the glued torus `S_{a₀}`
(`gwIsoO_Psi`, `(b, w) ↦ ((S_{a₀}, j(b)), ⊕_{a₀} η_w)`, `GWMemoir.GwIsoOffUnif`).

The torus `S_a` is `ℂ / (iℤ + τ(a)ℤ)` with `τ(a) = R(a) + 2 + iϑ(a)` (`gwIsoT_P`,
`gwIsoT_Phi_bijective`); multiplied by `1/i` this is `ℂ / (ℤ + (τ(a)/i)ℤ)`, the modulus
`(R(a) + 2 + iϑ(a))/i` up to sign.  The shape of `S_a` relative to `S_{a₀}` is
`τ(a) - τ₀ = (R(a) - R(a₀)) + i(ϑ(a) - ϑ(a₀))` (`gwIsoO_shape`); in the convention
`ℤ + τℤ` it is `(τ(a) - τ₀)/i`.

* **`gwIsoO_trans_shape`**: an isomorphism `Ψ(a, v) → Ψ'(b, w)` with `a ≠ 0` forces
  `R(a) = R(a₀) + Re b` and `ϑ(a) ≡ ϑ(a₀) + Im b mod ℤ`; with `|ϑ(a) - ϑ(a₀)| < 1/4` this is
  `b = τ(a) - τ₀` (`gwIsoO_trans_b`).
* **`gwIsoO_trans_fibre`**: over `a = a₀` an isomorphism `Ψ(a₀, v) → Ψ'(b, w)` forces `b = 0`
  and `w = g v` for some `g ∈ ℤ/2`, and it is `Ψ'(g, (0, v))`; `Ψ(a₀, v) = Ψ'(0, v)`
  (`gwIsoO_Psi_zero`) is the common point.
* **`gwIsoO_trans_iso_of`** and **`gwIsoO_trans_section`**: for `b = τ(a) - τ₀`, `Ψ(a, v) ≅
  Ψ'(b, w)` holds iff `⊕_{a₀} η_{g w} ∘ φ_a = ⊕_a η_v` for some `g ∈ ℤ/2`, where
  `φ_a : S_a → (S_{a₀}, j(b))` is the identity of `T_{τ(a)}` (`gwIsoO_isoShape`);
  **`gwIsoO_trans_w_unique`**: such a `w ∈ K_{a₀}` is unique.
* **`gwIsoO_trans_iff_partial`**: for `a ≠ 0` with `|τ(a) - τ₀| < 1/4`, the point `(a, v)` lies in
  the transition set `M(Ψ, Ψ')` iff `⊕_a η_v ∘ φ_a⁻¹ = ⊕_{a₀} η_w` for some `w ∈ K_{a₀}`; the
  transition map is then `(a, v) ↦ (τ(a) - τ₀, w)`.  In the memoir every `H³` map on
  `(S_{a₀}, j(b))` is of the form `⊕_{a₀} η_w` (the splicing isomorphism); this is not formalized
  here, hence `_partial`.
* **`gwIsoO_witness`**: an atlas, weights, a neck and `a₀ ≠ 0` with all the hypotheses, for which
  `Ψ'` is centred at `Ψ(a₀, 0)` and `ℤ/2` moves a point of `O'`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.MPolyfold

noncomputable section

namespace GWMemoir

open Neck

section Trans

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KK" => ScSplicing.core (gwIsoKS_splicing S j hβ hF hD hδ0)
local notation "KO" => ScSplicing.core (gwIsoO_splicing S j hD hF hδ0 hβ ha1)
local notation "PF" => gwIsoF_Psi om S j hD hS hF hδ0 hδ hβ
local notation "PO" => gwIsoO_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ha" => gwIsoKP_a1_half hF ha1

theorem gwIsoO_trans_shape_aux (q : KK) (h : q.1.1 ≠ 0) (q' : KO) {α α' : StableMap om 1 3 (δ 0)}
    (f : StableMap.Iso α α') (hα : α = PF q) (hα' : α' = PO q') :
    glLength q.1.1 = glLength a₀ + q'.1.1.re ∧
      ∃ m : ℤ, glTwist q.1.1 = glTwist a₀ + q'.1.1.im + m := by
  rw [gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ h] at hα
  subst hα hα'
  exact (gwIsoO_shape_of_iso ha0 (ha) h (gwIsoG_core_lt S j hD hF hδ0 hβ q.2) q'.2.1 f.φ).1

/-- **An isomorphism `Ψ(a, v) → Ψ'(b, w)`, `a ≠ 0`, forces `τ(a) ≡ τ₀ + b mod iℤ`**:
`R(a) = R(a₀) + Re b` and `ϑ(a) ≡ ϑ(a₀) + Im b mod ℤ`. -/
theorem gwIsoO_trans_shape (q : KK) (h : q.1.1 ≠ 0) (q' : KO) (f : StableMap.Iso (PF q) (PO q')) :
    glLength q.1.1 = glLength a₀ + q'.1.1.re ∧
      ∃ m : ℤ, glTwist q.1.1 = glTwist a₀ + q'.1.1.im + m :=
  gwIsoO_trans_shape_aux om S j hD hS hF hδ0 hδ hβ ha0 ha1 q h q' f rfl rfl

/-- **With `|ϑ(a) - ϑ(a₀)| < 1/4`, an isomorphism `Ψ(a, v) → Ψ'(b, w)` forces
`b = τ(a) - τ₀`.** -/
theorem gwIsoO_trans_b (q : KK) (h : q.1.1 ≠ 0) (hϑ : |glTwist q.1.1 - glTwist a₀| < 1 / 4)
    (q' : KO) (f : StableMap.Iso (PF q) (PO q')) : q'.1.1 = gwIsoO_shape a₀ q.1.1 := by
  obtain ⟨hL, m, hm⟩ := gwIsoO_trans_shape om S j hD hS hF hδ0 hδ hβ ha0 ha1 q h q' f
  have hb : |q'.1.1.im| < 1 / 4 := (Complex.abs_im_le_norm _).trans_lt q'.2.1
  have hm0 : m = 0 := by
    have h1 : (m : ℝ) < 1 := by
      have := (abs_lt.1 hϑ).2
      have := (abs_lt.1 hb).1
      linarith
    have h2 : (-1 : ℝ) < m := by
      have := (abs_lt.1 hϑ).1
      have := (abs_lt.1 hb).2
      linarith
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  subst hm0
  apply Complex.ext
  · change q'.1.1.re = glLength q.1.1 - glLength a₀
    linarith
  · change q'.1.1.im = glTwist q.1.1 - glTwist a₀
    push_cast at hm
    linarith

/-- **Over `a = a₀`**: an isomorphism `Ψ(a₀, v) → Ψ'(b, w)` forces `b = 0` and `w = g v` for some
`g ∈ ℤ/2`, and it is the morphism `Ψ'(g, (0, v))`. -/
theorem gwIsoO_trans_fibre (v : SE 0) (hv : gwIsoKS_proj S j hβ hF hD a₀ v = v) (q' : KO)
    (f : StableMap.Iso (PF ⟨(a₀, v), ha1, hv⟩) (PO q')) :
    q'.1.1 = 0 ∧ ∃ g : Multiplicative (ZMod 2),
      q'.1.2 = gwIso_actG A S δ h0 hmono g 0 v ∧
      gwIsoO_morG om S j hD hS hF hδ0 hβ ha0 ha1 g (gwIsoO_pt S j hD hF hδ0 hβ ha1 v hv) =
        ⟨PF ⟨(a₀, v), ha1, hv⟩, PO q', f⟩ := by
  have e := gwIsoO_Psi_zero om S j hD hS hF hδ0 hδ hβ ha0 ha1
    (gwIsoO_pt S j hD hF hδ0 hβ ha1 v hv) rfl
  obtain ⟨g, hg, hf⟩ := gwIsoO_full_aux om S j hD hS hF hδ0 hβ ha0 ha1
    (gwIsoO_pt S j hD hF hδ0 hβ ha1 v hv) q' f e.symm rfl
  exact ⟨(congrArg (fun p : KO => p.1.1) hg).symm, g,
    (congrArg (fun p : KO => p.1.2) hg).symm, hf⟩

/-- **Existence of the transition morphism**: for `b = τ(a) - τ₀` and `w ∈ K_{a₀}` with
`⊕_{a₀} η_w ∘ φ_a = ⊕_a η_v`, the map `φ_a` (the identity of `T_{τ(a)}`) is an isomorphism
`Ψ(a, v) → Ψ'(b, w)`. -/
theorem gwIsoO_trans_iso_of (q : KK) (h : q.1.1 ≠ 0) (q' : KO)
    (hb : q'.1.1 = gwIsoO_shape a₀ q.1.1)
    (hw : ∀ x, gwIsoG_u β a₀ (gwIsoU_eta hD q'.1.2)
      ((gwIsoO_isoShape ha0 (ha) h (gwIsoG_core_lt S j hD hF hδ0 hβ q.2)).φ x) =
        gwIsoG_u β q.1.1 (gwIsoU_eta hD q.1.2) x) :
    Nonempty (StableMap.Iso (PF q) (PO q')) := by
  obtain ⟨⟨a, v⟩, hq⟩ := q
  obtain ⟨⟨b, w⟩, hq'⟩ := q'
  change b = gwIsoO_shape a₀ a at hb
  subst hb
  rw [gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ h]
  exact ⟨⟨gwIsoO_isoShape ha0 (ha) h (gwIsoG_core_lt S j hD hF hδ0 hβ hq), hw⟩⟩

theorem gwIsoO_trans_section_aux (q : KK) (h : q.1.1 ≠ 0) (q' : KO)
    (hb : q'.1.1 = gwIsoO_shape a₀ q.1.1) {α α' : StableMap om 1 3 (δ 0)}
    (f : StableMap.Iso α α') (hα : α = PF q) (hα' : α' = PO q') :
    ∃ g : Multiplicative (ZMod 2), ∀ x,
      gwIsoG_u β a₀ (gwIsoU_eta hD (gwIso_actG A S δ h0 hmono g 0 q'.1.2))
        ((gwIsoO_isoShape ha0 (ha) h (gwIsoG_core_lt S j hD hF hδ0 hβ q.2)).φ x) =
        gwIsoG_u β q.1.1 (gwIsoU_eta hD q.1.2) x := by
  obtain ⟨⟨a, v⟩, hq⟩ := q
  obtain ⟨⟨b, w⟩, hq'⟩ := q'
  change b = gwIsoO_shape a₀ a at hb
  subst hb
  rw [gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ h] at hα
  subst hα hα'
  set ψ := gwIsoO_isoShape ha0 (ha) h (gwIsoG_core_lt S j hD hF hδ0 hβ hq)
  have hcomm : ∀ x, gwIsoG_u β a₀ (gwIsoU_eta hD w) (f.φ.φ x) =
      gwIsoG_u β a (gwIsoU_eta hD v) x := f.comm
  let aut : (gwIsoO_dom ha0 (ha) (gwIsoO_shape a₀ a)).Iso
      (gwIsoO_dom ha0 (ha) (gwIsoO_shape a₀ a)) := ψ.symm.trans f.φ
  have haut : ∀ x, aut.φ (ψ.φ x) = f.φ.φ x := fun x =>
    congrArg f.φ.φ (ψ.φ.symm_apply_apply x)
  obtain ⟨g, hg⟩ : ∃ g : Multiplicative (ZMod 2),
      ∀ y, aut.φ y = (gwIsoT_dIso ha0 (ha) g).φ y := by
    rcases gwIsoO_dom_aut ha0 (ha) hq'.1 aut with e | e
    · exact ⟨1, fun y => (congrArg (fun φ => NodalSurface.Iso.φ φ y) e).trans
        (gwIsoG_dIso_one ha0 (ha) y).symm⟩
    · exact ⟨Multiplicative.ofAdd 1, fun y =>
        (congrArg (fun φ => NodalSurface.Iso.φ φ y) e).trans
          ((gwIsoO_Rn_apply ha0 (ha) _ y).trans (gwIsoG_dIso_of_one ha0 (ha) rfl y).symm)⟩
  refine ⟨g, fun x => ?_⟩
  refine (gwIsoG_obj_act S hD hβ ha0 (ha) g w (ψ.φ x)).trans ?_
  refine Eq.trans ?_ (hcomm x)
  exact congrArg (gwIsoG_u β a₀ (gwIsoU_eta hD w)) ((hg _).symm.trans (haut x))

/-- **The transition morphisms give the sections**: for `b = τ(a) - τ₀`, an isomorphism
`Ψ(a, v) → Ψ'(b, w)` gives `g ∈ ℤ/2` with `⊕_{a₀} η_{g w} ∘ φ_a = ⊕_a η_v`. -/
theorem gwIsoO_trans_section (q : KK) (h : q.1.1 ≠ 0) (q' : KO)
    (hb : q'.1.1 = gwIsoO_shape a₀ q.1.1) (f : StableMap.Iso (PF q) (PO q')) :
    ∃ g : Multiplicative (ZMod 2), ∀ x,
      gwIsoG_u β a₀ (gwIsoU_eta hD (gwIso_actG A S δ h0 hmono g 0 q'.1.2))
        ((gwIsoO_isoShape ha0 (ha) h (gwIsoG_core_lt S j hD hF hδ0 hβ q.2)).φ x) =
        gwIsoG_u β q.1.1 (gwIsoU_eta hD q.1.2) x :=
  gwIsoO_trans_section_aux om S j hD hS hF hδ0 hδ hβ ha0 ha1 q h q' hb f rfl rfl

include hS hδ0 in
/-- **The section `w` is unique**: `⊕_{a₀} η_w ∘ φ_a = ⊕_{a₀} η_{w'} ∘ φ_a` with `w, w' ∈ K_{a₀}`
forces `w = w'`. -/
theorem gwIsoO_trans_w_unique {a : ℂ} (h : a ≠ 0) (ha' : ‖a‖ < 1 / 2) {w w' : SE 0}
    (hw : gwIsoKS_proj S j hβ hF hD a₀ w = w) (hw' : gwIsoKS_proj S j hβ hF hD a₀ w' = w')
    (he : ∀ x, gwIsoG_u β a₀ (gwIsoU_eta hD w) ((gwIsoO_isoShape ha0 (ha) h ha').φ x) =
      gwIsoG_u β a₀ (gwIsoU_eta hD w') ((gwIsoO_isoShape ha0 (ha) h ha').φ x)) :
    w = w' := by
  set ψ := gwIsoO_isoShape ha0 (ha) h ha'
  refine gwIsoF_eta_inj S hβ hD hS hF hδ0 ha0 (j := j) ⟨ha1, hw⟩ ⟨ha1, hw'⟩ (funext fun y => ?_)
  have hy : ψ.φ (ψ.φ.symm y) = y := ψ.φ.apply_symm_apply y
  rw [← hy]
  exact he _

/-- At `a = a₀` the shape `τ(a₀) - τ₀ = 0` satisfies the bound of `gwIsoO_trans_iff_partial`. -/
lemma gwIsoO_shape_self_lt : ‖gwIsoO_shape a₀ a₀‖ < 1 / 4 := by
  rw [gwIsoO_shape_self, norm_zero]
  norm_num

/-- **The transition set `M(Ψ, Ψ')` over `(a, v)`** (Definition 3.11, Theorem 3.13), for `a ≠ 0`
with `|τ(a) - τ₀| < 1/4`: `Ψ(a, v) ≅ Ψ'(b, w)` for some `(b, w) ∈ O'` iff
`⊕_a η_v = ⊕_{a₀} η_w ∘ φ_a` for some `w ∈ K_{a₀}`; then `b = τ(a) - τ₀`, and `w` is unique
up to `ℤ/2`.  The memoir's splicing isomorphism makes the right-hand side hold for every `(a, v)`
near `(a₀, v₀)`; that step is not formalized here. -/
theorem gwIsoO_trans_iff_partial (q : KK) (h : q.1.1 ≠ 0)
    (hs : ‖gwIsoO_shape a₀ q.1.1‖ < 1 / 4) :
    (∃ q' : KO, Nonempty (StableMap.Iso (PF q) (PO q'))) ↔
      ∃ w : SE 0, gwIsoKS_proj S j hβ hF hD a₀ w = w ∧ ∀ x,
        gwIsoG_u β a₀ (gwIsoU_eta hD w)
          ((gwIsoO_isoShape ha0 (ha) h (gwIsoG_core_lt S j hD hF hδ0 hβ q.2)).φ x) =
          gwIsoG_u β q.1.1 (gwIsoU_eta hD q.1.2) x := by
  constructor
  · rintro ⟨q', ⟨f⟩⟩
    have hϑ : |glTwist q.1.1 - glTwist a₀| < 1 / 4 :=
      (Complex.abs_im_le_norm (gwIsoO_shape a₀ q.1.1)).trans_lt hs
    have hb := gwIsoO_trans_b om S j hD hS hF hδ0 hδ hβ ha0 ha1 q h hϑ q' f
    obtain ⟨g, hg⟩ := gwIsoO_trans_section om S j hD hS hF hδ0 hδ hβ ha0 ha1 q h q' hb f
    refine ⟨gwIso_actG A S δ h0 hmono g 0 q'.1.2, ?_, hg⟩
    exact (gwIsoKS_actG_proj S j hβ hF hD g a₀ q'.1.2).trans
      (congrArg (gwIso_actG A S δ h0 hmono g 0) q'.2.2)
  · rintro ⟨w, hw, he⟩
    exact ⟨⟨(gwIsoO_shape a₀ q.1.1, w), hs, hw⟩,
      gwIsoO_trans_iso_of om S j hD hS hF hδ0 hδ hβ ha0 ha1 q h _ rfl he⟩

end Trans

/-! ## Local and tangent faithfulness of `Ψ'` -/

section Faith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ΨO" => gwIsoO_unif_partial om S j hD hS hF hδ0 hβ ha0 ha1

include hδ in
/-- **`Ψ'` is locally faithful**, for `E ≠ 0`: no `g ≠ 1` of `ℤ/2` is the identity near a point
`(b, v)` of `O'`, since the line `t ↦ (b, v + t w)` lies in `O'` and `R w ≠ w`. -/
theorem gwIsoO_isLocallyFaithful [Nontrivial E] : IsLocallyFaithful (ΨO) := by
  intro g q hq
  obtain ⟨w, hwm, hwK⟩ := gwIsoF_exists_moved S j hD hS hF hδ0 hδ hβ
  set b : ℂ := q.down.1.1
  set v : SE 0 := q.down.1.2
  have hb : ‖b‖ < 1 / 4 := q.down.2.1
  have hKv : gwIsoKS_proj S j hβ hF hD a₀ v = v := q.down.2.2
  have hKw : gwIsoKS_proj S j hβ hF hD a₀ w = w := (hwK a₀ ha1).2
  let e : ℝ → (ΨO).O := fun t => ULift.up ⟨(b, v + t • w), hb, by
    change gwIsoKS_proj S j hβ hF hD a₀ (v + t • w) = v + t • w
    rw [map_add, map_smul, hKv, hKw]⟩
  have he : Continuous e := continuous_uliftUp.comp
    ((continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const))).subtype_mk _)
  have he0 : e 0 = q := ULift.ext _ _ (Subtype.ext (Prod.ext rfl (by
    change v + (0 : ℝ) • w = v
    rw [zero_smul, add_zero])))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (ΨO).act.smul g (e t) = e t := by
    have := he.tendsto 0
    rw [he0] at this
    exact this.eventually hq
  have hlin : ∀ᶠ t in 𝓝 (0 : ℝ),
      gwIso_actG A S δ h0 hmono g.down 0 (v + t • w) = v + t • w :=
    hev.mono fun t ht => congrArg (fun p : (ΨO).O => p.down.1.2) ht
  have e0 : v + (0 : ℝ) • w = v := by rw [zero_smul, add_zero]
  have hv0 : gwIso_actG A S δ h0 hmono g.down 0 v = v :=
    (congrArg (gwIso_actG A S δ h0 hmono g.down 0) e0.symm).trans (hlin.self_of_nhds.trans e0)
  obtain ⟨t, ht, ht0⟩ := ((hlin.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0))).exists
  have e3 : gwIso_actG A S δ h0 hmono g.down 0 (v + t • w) =
      gwIso_actG A S δ h0 hmono g.down 0 v + t • gwIso_actG A S δ h0 hmono g.down 0 w :=
    (map_add (gwIso_actG A S δ h0 hmono g.down 0) v (t • w)).trans
      (congrArg (fun z => gwIso_actG A S δ h0 hmono g.down 0 v + z)
        (map_smul (gwIso_actG A S δ h0 hmono g.down 0) t w))
  have h3 := (congrArg (fun z => z + t • gwIso_actG A S δ h0 hmono g.down 0 w) hv0).symm.trans
    (e3.symm.trans ht)
  have hw : gwIso_actG A S δ h0 hmono g.down 0 w = w :=
    smul_right_injective (SE 0) (ht0 : t ≠ 0)
      (add_left_cancel (G := (sectionScale A δ h0 hmono).lvl 0) h3)
  exact ULift.ext _ _ (gwIsoU_eq_one_of_moved S hD hwm hw)

include hδ in
/-- **`Ψ'` is tangent-faithful at every smooth point**, for `E ≠ 0`: as for `Ψ`
(`gwIsoF_isTangentFaithfulAt`), `Tg = id` at `(b, v)` gives `g π_{a₀} = π_{a₀}` on `SE₀`, and
`π_{a₀} w = w` for the vector `w` of `gwIsoF_exists_moved`. -/
theorem gwIsoO_isTangentFaithfulAt [Nontrivial E] (y : (ΨO).P.SmoothLevel) :
    IsTangentFaithfulAt (ΨO) y := by
  intro g _ hT
  obtain ⟨w, hwm, hwK⟩ := gwIsoF_exists_moved S j hD hS hF hδ0 hδ hβ
  set SP := gwIsoO_splicing S j hD hF hδ0 hβ ha1
  let χ := saURetractChart (gwIsoO_isScRetract_core S j hD hF hδ0 hβ ha1)
    (gwIsoO_o0 S j hD hF hδ0 hβ ha1)
  have hχ : (ΨO).P.IsChart χ := (gwIsoO_poly S j hD hF hδ0 hβ ha1).isChart_of_mem (mem_singleton _)
  let x₀ := (ΨO).P.levelVal 1 ((ΨO).P.smoothIncl y 1)
  have hx₀ : x₀ ∈ (ΨO).P.levelSet 1 := ((ΨO).P.smoothIncl y 1).2
  set X : ((ScBanach.const ℂ).prod SE) 1 := levelLift χ 1 x₀
  have hXb : ((ScBanach.const ℂ).prod SE).toBase 1 X = x₀.down.1 :=
    (ΨO).P.toBase_levelLift hχ (mem_univ _) hx₀
  have hXr : X ∈ ((ScBanach.const ℂ).prod SE).lvlSet SP.retraction.retract 1 := by
    rw [ScBanach.mem_lvlSet, SP.retraction_retract, hXb]
    exact x₀.down.2
  set b : ℂ := (((ScBanach.const ℂ).prod SE).toBase 1 X).1
  have hinv : ∀ w₁ : SE 1, gwIso_actG A S δ h0 hmono g.down 0
      (SP.proj b ((SE).toBase 1 w₁)) = SP.proj b ((SE).toBase 1 w₁) := by
    intro w₁
    set u : ((ScBanach.const ℂ).prod SE) 0 :=
      (((0 : (ScBanach.const ℂ) 0), SP.proj b ((SE).toBase 1 w₁)) : ((ScBanach.const ℂ).prod SE) 0)
    have hu : (X, u) ∈ retractTangent χ.model.E χ.model.C χ.model.O := by
      change ((X, u) : ((ScBanach.const ℂ).prod SE).tangent 0) ∈
        retractTangent ((ScBanach.const ℂ).prod SE) (univ ×ˢ univ) SP.core
      rw [← SP.retraction_retract, retractTangent_eq, SP.retraction.mem_tangent_iff_mem_range hXr]
      exact ⟨_, gwIsoF_scDeriv_retr SP (SP.retraction.lvlSet_retract_subset 1 hXr) w₁⟩
    let α : (ΨO).P.TangentSpace := TangentSpace.mk (TangentPre.ofVec hχ hu)
    have hα : α ∈ (ΨO).P.tangentFiber ((ΨO).P.smoothIncl y 1) := by
      refine MPolyfold.level_ext ?_
      change χ.symm (χ.model.E.toBase 1 (levelLift χ 1 x₀)) = x₀
      exact (congrArg χ.symm ((ΨO).P.toBase_levelLift hχ (mem_univ _) hx₀)).trans
        (χ.symm_apply_apply (mem_univ _))
    have hαχ : α ∈ tangentChartSet χ := mem_univ _
    have hL := tangentChartMap_tangentMap_of_linear ((ΨO).smooth_smul g) hχ hχ
      (gwIsoF_opP S hD g.down) (fun _ _ => mem_univ _) (fun _ _ => rfl) hαχ
    rw [show tangentMap ((ΨO).smooth_smul g) α = α from hT α hα] at hL
    have e1 : (tangentChartMap hχ α).2 = u := congrArg Prod.snd (tangentChartMap_mk_ofVec hχ hu)
    have e2 : (tangentChartMap hχ α).2 =
        gwIsoF_opP S hD g.down 0 (tangentChartMap hχ α).2 := congrArg Prod.snd hL
    rw [e1] at e2
    exact (congrArg Prod.snd e2).symm
  have hd : Dense (Submodule.span ℝ (range ((SE).toBase 1)) : Set (SE 0)) :=
    Dense.mono Submodule.subset_span ((SE).denseRange_inclK 0 1)
  have hall : (gwIso_actG A S δ h0 hmono g.down 0).comp (SP.proj b) = SP.proj b := by
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨w₁, rfl⟩
    exact hinv w₁
  have hwa : SP.proj b w = w := (hwK a₀ ha1).2
  have h2 : gwIso_actG A S δ h0 hmono g.down 0 w = w :=
    (congrArg (gwIso_actG A S δ h0 hmono g.down 0) hwa.symm).trans
      ((congrArg (fun L : SE 0 →L[ℝ] SE 0 => L w) hall).trans hwa)
  exact ULift.ext _ _ (gwIsoU_eq_one_of_moved S hD hwm h2)

end Faith

/-! ## Witness -/

section Witness

/-- **Witness for `Ψ'`**: for every `E ≠ 0`, every symplectic form `ω` and every cut-off `β`
there are an atlas with an `R`-symmetry, stereographic neck charts and `gwIsoKI_Far`, a neck
`j`, weights `δ_m = π - 1/(m+2)` with the density of the smooth sections, and `a₀ ≠ 0` with
`|a₀| < a₁`, such that `Ψ'` is centred at `Ψ'(0, 0) = Ψ(a₀, 0)` and `ℤ/2` moves a point of `O'`
(so the isotropy group `ℤ/2` acts effectively). -/
theorem gwIsoO_witness {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ}
    (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      (gwIsoO_center om S j hD hS hF nodeWeights_spec.1 hβ ha0 ha1 0 (map_zero _)).1 =
          gwIsoF_Psi om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
            ⟨(a₀, 0), ha1, map_zero _⟩ ∧
        (gwIsoO_unif_partial om S j hD hS hF nodeWeights_spec.1 hβ ha0 ha1).IsCentredAt
          (gwIsoO_center om S j hD hS hF nodeWeights_spec.1 hβ ha0 ha1 0 (map_zero _)) ∧
        ∃ (g : (gwIsoO_unif_partial om S j hD hS hF nodeWeights_spec.1 hβ ha0 ha1).G)
          (q : (gwIsoO_unif_partial om S j hD hS hF nodeWeights_spec.1 hβ ha0 ha1).O),
          g ≠ 1 ∧ g • q ≠ q := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  have hD := gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS
  have hδ := nodeWeights_spec.2.2 0
  have hδ0 := nodeWeights_spec.1
  have ha1 := gwIsoKP_a1_pos (A := A) hF
  set a : ℂ := ((gwIsoKP_a1 A hF / 2 : ℝ) : ℂ)
  have hna : ‖a‖ = gwIsoKP_a1 A hF / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlt : ‖a‖ < gwIsoKP_a1 A hF := by rw [hna]; linarith
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at hna; linarith
  obtain ⟨w, hwm, hwK⟩ := gwIsoF_exists_moved S j hD hS hF hδ0 hδ hβ
  refine ⟨A, S, j, hD, hS, hF, a, ha0, hlt,
    gwIsoO_center_val om S j hD hS hF hδ0 hδ hβ ha0 hlt 0 (map_zero _),
    gwIsoO_unif_partial_isCentredAt om S j hD hS hF hδ0 hβ ha0 hlt 0 (map_zero _)
      (map_zero _), ?_⟩
  refine ⟨ULift.up (Multiplicative.ofAdd 1),
    ULift.up (gwIsoO_pt S j hD hF hδ0 hβ hlt w (hwK a hlt).2),
    fun h => gwIso_one_ne_zero (congrArg (fun g : GwIsoUG => Multiplicative.toAdd g.down) h),
    fun h => hwm ?_⟩
  exact congrArg (fun p : gwIsoO_O S j hD hF hδ0 hβ hlt => p.down.1.2) h

end Witness

end GWMemoir
