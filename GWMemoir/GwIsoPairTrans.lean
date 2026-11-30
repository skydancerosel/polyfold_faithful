import GWMemoir.GwIsoPairShape

/-!
# The transitions from `Ψ` to `Ψ'` near `a₀`: graphs over the open set `W`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.11 and
Theorem 3.13 (pp. 68–70), for the uniformizer `Ψ` at the self-node of `sphereNode`, whose
objects over `a ≠ 0` are the glued maps `(S_a, ⊕_a η_v)` (`gwIsoG_obj`), and the uniformizer
`Ψ'(b, w) = ((S_{a₀}, j(b)), ⊕_{a₀} η_w)` at the glued torus `S_{a₀}` (`gwIsoO_Psi`).

The statements are about the objects `gwIsoG_obj a v`, for every `v`, so they hold for `Ψ` over
either core (`gwIsoF_Psi`, `gwIsoLF_Psi`); the fibre over `a₀` uses the core `K_{a₀}` of `Ψ'`.

The open set `W ∋ a₀` and the shape `τ̃(a) - τ₀` are those of `GWMemoir.GwIsoPairShape`;
`φ_a : S_a ≅ (S_{a₀}, j(τ̃(a) - τ₀))` is `gwIsoPa_isoShape`.

* **`gwIsoPa_trans_b`**: for `a ∈ W`, an isomorphism `Ψ(a, v) → Ψ'(b, w)` forces
  `b = τ̃(a) - τ₀`.
* **`gwIsoPa_trans_section`**: it is `g_{a₀} ∘ φ_a` for some `g ∈ ℤ/2`, and
  `⊕_{a₀} η_{g w} ∘ φ_a = ⊕_a η_v`; conversely `gwIsoPa_trans_iso_of`.
* **`gwIsoPa_trans_iff`**: `(a, v)`, `a ∈ W`, lies in the transition set `M(Ψ, Ψ')` iff
  `⊕_a η_v ∘ φ_a⁻¹ = ⊕_{a₀} η_w` for some `w ∈ K_{a₀}`, unique (`gwIsoPa_trans_w_unique`).
* **`gwIsoPa_trans_targets`**, **`gwIsoPa_trans_graph`**: the transition set over `W` is the
  union of the graphs of `(a, v) ↦ (τ̃(a) - τ₀, w(a, v))` and `(a, v) ↦ (τ̃(a) - τ₀, R w(a, v))`
  on the set `D` of such `(a, v)` (`gwIsoPa_D`, `gwIsoPa_tmap`).
* **`gwIsoPa_isoShape_self`**, **`gwIsoPa_tmap_self`**: `φ_{a₀}` is the identity, and for `v` in
  the core fibre `K_{a₀}` the point `(a₀, v)` lies in `D` with `w(a₀, v) = v`.

That `D` contains a neighbourhood of `(a₀, v₀)` is the splicing isomorphism of §2.4
(`⊕_{a₀}` maps `K_{a₀}` onto `H³(S_{a₀})`), and the sc-smoothness of `(a, v) ↦ w(a, v)` needs in
addition the sc-smoothness of `(a, v) ↦ ⊕_a η_v ∘ φ_a⁻¹`; neither is formalized here.  The
first component `a ↦ τ̃(a) - τ₀` is `C^∞` (`gwIsoPa_shape_contDiffOn`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-- `g * g = 1` in `ℤ/2`. -/
lemma gwIsoPa_mul_self : ∀ g : Multiplicative (ZMod 2), g * g = 1 := by decide

section Trans

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KO" => ScSplicing.core (gwIsoO_splicing S j hD hF hδ0 hβ ha1)
local notation "PO" => gwIsoO_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "GO" => gwIsoG_obj om hD hS hβ
local notation "ACT" => gwIso_actG A S δ h0 hmono

lemma gwIsoPa_actG_invol (g : Multiplicative (ZMod 2)) (x : SE 0) :
    ACT g 0 (ACT g 0 x) = x := by
  have h1 := gwIso_actG_mul A S δ h0 hmono g g 0 x
  rw [gwIsoPa_mul_self] at h1
  exact h1.symm.trans (gwIso_actG_one A S δ h0 hmono 0 x)

/-- **For `a ∈ W`, an isomorphism `Ψ(a, v) → Ψ'(b, w)` forces `b = τ̃(a) - τ₀`.** -/
theorem gwIsoPa_trans_b {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v : SE 0) (q' : KO)
    (f : StableMap.Iso (GO (gwIsoPa_W_ne hW) hW.2.1 v) (PO q')) :
    q'.1.1 = gwIsoPa_shape a₀ a :=
  gwIsoPa_shape_of_iso ha0 (ha) hW q'.2.1 f.φ

/-- **Every isomorphism `Ψ(a, v) → Ψ'(b, w)`, `0 < |a| < 1/2`, has `a ∈ W` and
`b = τ̃(a) - τ₀`**: the whole transition set `M(Ψ, Ψ')` lies over `W`. -/
theorem gwIsoPa_trans_mem_W {a : ℂ} (h : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (v : SE 0) (q' : KO)
    (f : StableMap.Iso (GO h ha' v) (PO q')) :
    a ∈ gwIsoPa_W a₀ ∧ q'.1.1 = gwIsoPa_shape a₀ a :=
  gwIsoPa_shape_of_iso' ha0 (ha) h ha' q'.2.1 f.φ

/-- **Existence of the transition morphism**: for `b = τ̃(a) - τ₀` and `w` with
`⊕_{a₀} η_w ∘ φ_a = ⊕_a η_v`, the map `φ_a` is an isomorphism `Ψ(a, v) → Ψ'(b, w)`. -/
theorem gwIsoPa_trans_iso_of {a : ℂ} (hV : a ∈ gwIsoPa_V a₀) (ha' : ‖a‖ < 1 / 2) (v : SE 0)
    (q' : KO) (hb : q'.1.1 = gwIsoPa_shape a₀ a)
    (hw : ∀ x, gwIsoG_u β a₀ (gwIsoU_eta hD q'.1.2)
      ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_ne_zero_of_mem hV) ha').φ x) =
        gwIsoG_u β a (gwIsoU_eta hD v) x) :
    Nonempty (StableMap.Iso (GO (gwIsoPa_ne_zero_of_mem hV) ha' v) (PO q')) := by
  obtain ⟨⟨b, w⟩, hq'⟩ := q'
  change b = _ at hb
  subst hb
  exact ⟨⟨gwIsoPa_isoShape ha0 (ha) _ ha', hw⟩⟩

/-- **Every transition morphism is `g_{a₀} ∘ φ_a`**: for `b = τ̃(a) - τ₀`, an isomorphism
`f : Ψ(a, v) → Ψ'(b, w)` is `g_{a₀} ∘ φ_a` for some `g ∈ ℤ/2`, and
`⊕_{a₀} η_{g w} ∘ φ_a = ⊕_a η_v`. -/
theorem gwIsoPa_trans_section {a : ℂ} (hV : a ∈ gwIsoPa_V a₀) (ha' : ‖a‖ < 1 / 2) (v : SE 0)
    (q' : KO) (hb : q'.1.1 = gwIsoPa_shape a₀ a)
    (f : StableMap.Iso (GO (gwIsoPa_ne_zero_of_mem hV) ha' v) (PO q')) :
    ∃ g : Multiplicative (ZMod 2),
      (∀ x, f.φ.φ x = (gwIsoT_dIso ha0 (ha) g).φ
        ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_ne_zero_of_mem hV) ha').φ x)) ∧
      ∀ x, gwIsoG_u β a₀ (gwIsoU_eta hD (ACT g 0 q'.1.2))
        ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_ne_zero_of_mem hV) ha').φ x) =
          gwIsoG_u β a (gwIsoU_eta hD v) x := by
  obtain ⟨⟨b, w⟩, hq'⟩ := q'
  change b = _ at hb
  subst hb
  set ψ := gwIsoPa_isoShape ha0 (ha) (gwIsoPa_ne_zero_of_mem hV) ha'
  have hcomm : ∀ x, gwIsoG_u β a₀ (gwIsoU_eta hD w) (f.φ.φ x) =
      gwIsoG_u β a (gwIsoU_eta hD v) x := f.comm
  let aut : (gwIsoO_dom ha0 (ha) (gwIsoPa_shape a₀ a)).Iso
      (gwIsoO_dom ha0 (ha) (gwIsoPa_shape a₀ a)) := ψ.symm.trans f.φ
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
  refine ⟨g, fun x => (haut x).symm.trans (hg _), fun x => ?_⟩
  refine (gwIsoG_obj_act S hD hβ ha0 (ha) g w (ψ.φ x)).trans ?_
  refine Eq.trans ?_ (hcomm x)
  exact congrArg (gwIsoG_u β a₀ (gwIsoU_eta hD w)) ((hg _).symm.trans (haut x))

include hS hδ0 in
/-- **The section `w` is unique**: `⊕_{a₀} η_w ∘ φ_a = ⊕_{a₀} η_{w'} ∘ φ_a` with
`w, w' ∈ K_{a₀}` forces `w = w'`. -/
theorem gwIsoPa_trans_w_unique {a : ℂ} (hV : a ∈ gwIsoPa_V a₀) (ha' : ‖a‖ < 1 / 2)
    {w w' : SE 0} (hw : gwIsoKS_proj S j hβ hF hD a₀ w = w)
    (hw' : gwIsoKS_proj S j hβ hF hD a₀ w' = w')
    (he : ∀ x, gwIsoG_u β a₀ (gwIsoU_eta hD w)
      ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_ne_zero_of_mem hV) ha').φ x) =
      gwIsoG_u β a₀ (gwIsoU_eta hD w')
        ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_ne_zero_of_mem hV) ha').φ x)) :
    w = w' := by
  set ψ := gwIsoPa_isoShape ha0 (ha) (gwIsoPa_ne_zero_of_mem hV) ha'
  refine gwIsoF_eta_inj S hβ hD hS hF hδ0 ha0 (j := j) ⟨ha1, hw⟩ ⟨ha1, hw'⟩ (funext fun y => ?_)
  have hy : ψ.φ (ψ.φ.symm y) = y := ψ.φ.apply_symm_apply y
  rw [← hy]
  exact he _

/-- **The transition set `M(Ψ, Ψ')` over `a ∈ W`**: `Ψ(a, v) ≅ Ψ'(b, w)` for some `(b, w) ∈ O'`
iff `⊕_a η_v = ⊕_{a₀} η_w ∘ φ_a` for some `w ∈ K_{a₀}`; then `b = τ̃(a) - τ₀`. -/
theorem gwIsoPa_trans_iff {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v : SE 0) :
    (∃ q' : KO, Nonempty (StableMap.Iso (GO (gwIsoPa_W_ne hW) hW.2.1 v) (PO q'))) ↔
      ∃ w : SE 0, gwIsoKS_proj S j hβ hF hD a₀ w = w ∧ ∀ x,
        gwIsoG_u β a₀ (gwIsoU_eta hD w)
          ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1).φ x) =
          gwIsoG_u β a (gwIsoU_eta hD v) x := by
  constructor
  · rintro ⟨q', ⟨f⟩⟩
    have hb := gwIsoPa_trans_b om S j hD hS hF hδ0 hβ ha0 ha1 hW v q' f
    obtain ⟨g, -, hg⟩ :=
      gwIsoPa_trans_section om S j hD hS hF hδ0 hβ ha0 ha1 hW.1 hW.2.1 v q' hb f
    refine ⟨ACT g 0 q'.1.2, ?_, hg⟩
    exact (gwIsoKS_actG_proj S j hβ hF hD g a₀ q'.1.2).trans
      (congrArg (ACT g 0) q'.2.2)
  · rintro ⟨w, hw, he⟩
    exact ⟨⟨(gwIsoPa_shape a₀ a, w), hW.2.2, hw⟩,
      gwIsoPa_trans_iso_of om S j hD hS hF hδ0 hβ ha0 ha1 hW.1 hW.2.1 v _ rfl he⟩

include hS hδ0 in
/-- **The targets over `(a, v)`, `a ∈ W`, are `(τ̃(a) - τ₀, w)` and `(τ̃(a) - τ₀, R w)`**, where
`w ∈ K_{a₀}` is the section with `⊕_{a₀} η_w ∘ φ_a = ⊕_a η_v`. -/
theorem gwIsoPa_trans_targets {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v : SE 0) {w : SE 0}
    (hw : gwIsoKS_proj S j hβ hF hD a₀ w = w)
    (he : ∀ x, gwIsoG_u β a₀ (gwIsoU_eta hD w)
      ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1).φ x) =
        gwIsoG_u β a (gwIsoU_eta hD v) x) (q' : KO) :
    Nonempty (StableMap.Iso (GO (gwIsoPa_W_ne hW) hW.2.1 v) (PO q')) ↔
      q'.1 = (gwIsoPa_shape a₀ a, w) ∨
        q'.1 = (gwIsoPa_shape a₀ a, ACT (Multiplicative.ofAdd 1) 0 w) := by
  constructor
  · rintro ⟨f⟩
    have hb := gwIsoPa_trans_b om S j hD hS hF hδ0 hβ ha0 ha1 hW v q' f
    obtain ⟨g, -, hg⟩ :=
      gwIsoPa_trans_section om S j hD hS hF hδ0 hβ ha0 ha1 hW.1 hW.2.1 v q' hb f
    have hK : gwIsoKS_proj S j hβ hF hD a₀ (ACT g 0 q'.1.2) = ACT g 0 q'.1.2 :=
      (gwIsoKS_actG_proj S j hβ hF hD g a₀ q'.1.2).trans (congrArg (ACT g 0) q'.2.2)
    have hu := gwIsoPa_trans_w_unique S j hD hS hF hδ0 hβ ha0 ha1 hW.1 hW.2.1 hK hw
      fun x => (hg x).trans (he x).symm
    have hq : q'.1.2 = ACT g 0 w := by
      rw [← hu, gwIsoPa_actG_invol]
    rcases gwIsoU_toAdd g with h | h
    · left
      have : g = 1 := Multiplicative.toAdd.injective h
      rw [this] at hq
      exact Prod.ext hb (hq.trans (gwIso_actG_one A S δ h0 hmono 0 w))
    · right
      have : g = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h
      rw [this] at hq
      exact Prod.ext hb hq
  · rintro (e | e)
    · exact gwIsoPa_trans_iso_of om S j hD hS hF hδ0 hβ ha0 ha1 hW.1 hW.2.1 v q'
        (congrArg Prod.fst e) (fun x => by rw [congrArg Prod.snd e]; exact he x)
    · obtain ⟨f⟩ := gwIsoPa_trans_iso_of om S j hD hS hF hδ0 hβ ha0 ha1 hW.1 hW.2.1 v
        ⟨(gwIsoPa_shape a₀ a, w), hW.2.2, hw⟩ rfl he
      obtain ⟨⟨b', w'⟩, hq'⟩ := q'
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact ⟨f.trans (gwIsoO_iso om S hD hS hF hβ ha0 ha1 (gwIsoO_P a₀ (gwIsoPa_shape a₀ a))
        (Multiplicative.ofAdd 1) w)⟩

/-- **The domain `D` of the transition map** `M(Ψ, Ψ')` over `W`: the `(a, v)`, `a ∈ W`, with
`⊕_a η_v ∘ φ_a⁻¹ = ⊕_{a₀} η_w` for some `w ∈ K_{a₀}`. -/
def gwIsoPa_D : Set (ℂ × SE 0) :=
  {p | ∃ hW : p.1 ∈ gwIsoPa_W a₀, ∃ w : SE 0, gwIsoKS_proj S j hβ hF hD a₀ w = w ∧ ∀ x,
    gwIsoG_u β a₀ (gwIsoU_eta hD w)
      ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1).φ x) =
      gwIsoG_u β p.1 (gwIsoU_eta hD p.2) x}

open Classical in
/-- **The section `w(a, v)`** on `D` (`0` off `D`). -/
def gwIsoPa_w (p : ℂ × SE 0) : SE 0 :=
  if h : p ∈ gwIsoPa_D S j hD hF hβ ha0 ha1 then h.choose_spec.choose else 0

/-- **The transition map** `(a, v) ↦ (τ̃(a) - τ₀, w(a, v))` on `D`. -/
def gwIsoPa_tmap (p : ℂ × SE 0) : ℂ × SE 0 :=
  (gwIsoPa_shape a₀ p.1, gwIsoPa_w S j hD hF hβ ha0 ha1 p)

lemma gwIsoPa_w_spec {p : ℂ × SE 0} (hp : p ∈ gwIsoPa_D S j hD hF hβ ha0 ha1) :
    ∃ hW : p.1 ∈ gwIsoPa_W a₀,
      gwIsoKS_proj S j hβ hF hD a₀ (gwIsoPa_w S j hD hF hβ ha0 ha1 p) =
        gwIsoPa_w S j hD hF hβ ha0 ha1 p ∧ ∀ x,
      gwIsoG_u β a₀ (gwIsoU_eta hD (gwIsoPa_w S j hD hF hβ ha0 ha1 p))
        ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1).φ x) =
        gwIsoG_u β p.1 (gwIsoU_eta hD p.2) x := by
  refine ⟨hp.choose, ?_⟩
  unfold gwIsoPa_w
  rw [dif_pos hp]
  exact hp.choose_spec.choose_spec

/-- **The transition set `M(Ψ, Ψ')` over `W` is the union of two graphs**: for `a ∈ W`,
`Ψ(a, v) ≅ Ψ'(q')` iff `(a, v) ∈ D` and `q'` is `(τ̃(a) - τ₀, w(a, v))` or
`(τ̃(a) - τ₀, R w(a, v))`. -/
theorem gwIsoPa_trans_graph {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v : SE 0) (q' : KO) :
    Nonempty (StableMap.Iso (GO (gwIsoPa_W_ne hW) hW.2.1 v) (PO q')) ↔
      (a, v) ∈ gwIsoPa_D S j hD hF hβ ha0 ha1 ∧
        (q'.1 = gwIsoPa_tmap S j hD hF hβ ha0 ha1 (a, v) ∨
          q'.1 = Prod.map id (ACT (Multiplicative.ofAdd 1) 0)
            (gwIsoPa_tmap S j hD hF hβ ha0 ha1 (a, v))) := by
  constructor
  · intro hf
    have hD' : (a, v) ∈ gwIsoPa_D S j hD hF hβ ha0 ha1 := by
      obtain ⟨w, hw, he⟩ :=
        (gwIsoPa_trans_iff om S j hD hS hF hδ0 hβ ha0 ha1 hW v).1 ⟨q', hf⟩
      exact ⟨hW, w, hw, he⟩
    obtain ⟨hW', hw, he⟩ := gwIsoPa_w_spec S j hD hF hβ ha0 ha1 hD'
    exact ⟨hD', (gwIsoPa_trans_targets om S j hD hS hF hδ0 hβ ha0 ha1 hW v hw he q').1 hf⟩
  · rintro ⟨hD', h⟩
    obtain ⟨hW', hw, he⟩ := gwIsoPa_w_spec S j hD hF hβ ha0 ha1 hD'
    exact (gwIsoPa_trans_targets om S j hD hS hF hδ0 hβ ha0 ha1 hW v hw he q').2 h

/-- **The transition set `M(Ψ, Ψ')`**: for every `0 < |a| < 1/2`, `Ψ(a, v) ≅ Ψ'(q')` iff
`a ∈ W`, `(a, v) ∈ D` and `q'` is `(τ̃(a) - τ₀, w(a, v))` or `(τ̃(a) - τ₀, R w(a, v))`. -/
theorem gwIsoPa_trans_graph' {a : ℂ} (h : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (v : SE 0) (q' : KO) :
    Nonempty (StableMap.Iso (GO h ha' v) (PO q')) ↔
      a ∈ gwIsoPa_W a₀ ∧ (a, v) ∈ gwIsoPa_D S j hD hF hβ ha0 ha1 ∧
        (q'.1 = gwIsoPa_tmap S j hD hF hβ ha0 ha1 (a, v) ∨
          q'.1 = Prod.map id (ACT (Multiplicative.ofAdd 1) 0)
            (gwIsoPa_tmap S j hD hF hβ ha0 ha1 (a, v))) := by
  constructor
  · rintro ⟨f⟩
    have hW := (gwIsoPa_trans_mem_W om S j hD hS hF hδ0 hβ ha0 ha1 h ha' v q' f).1
    exact ⟨hW, (gwIsoPa_trans_graph om S j hD hS hF hδ0 hβ ha0 ha1 hW v q').1 ⟨f⟩⟩
  · rintro ⟨hW, hr⟩
    exact (gwIsoPa_trans_graph om S j hD hS hF hδ0 hβ ha0 ha1 hW v q').2 hr

/-- **`φ_{a₀}` is the identity of `S_{a₀}`.** -/
theorem gwIsoPa_isoShape_self (x : gwIsoT_Sa a₀) :
    (gwIsoPa_isoShape ha0 (ha) ha0 (ha)).φ x = x := by
  obtain ⟨ζ, hζ⟩ := gwIsoT_pi_surjective (gwIsoT_P a₀) (gwIsoT_e ha0 (ha) x)
  have h := gwIsoPa_isoShape_pi ha0 (ha) ha0 (ha) x hζ.symm
  have hQ : gwIsoO_P a₀ (gwIsoPa_shape a₀ a₀) = gwIsoT_P a₀ := by
    rw [gwIsoPa_shape_self, gwIsoO_P_zero]
  have hpi : (gwIsoT_pi (gwIsoO_P a₀ (gwIsoPa_shape a₀ a₀)) ζ : UnitAddCircle × UnitAddCircle) =
      gwIsoT_pi (gwIsoT_P a₀) ζ := by
    rw [gwIsoT_pi_apply, gwIsoT_pi_apply, hQ]
  apply (gwIsoT_e ha0 (ha)).injective
  exact h.trans (hpi.trans hζ)

include hS hδ0 in
/-- **The fibre over `a₀`**: for `v ∈ K_{a₀}`, `(a₀, v) ∈ D` and the transition map is
`(a₀, v) ↦ (0, v)`. -/
theorem gwIsoPa_tmap_self (v : SE 0) (hv : gwIsoKS_proj S j hβ hF hD a₀ v = v) :
    (a₀, v) ∈ gwIsoPa_D S j hD hF hβ ha0 ha1 ∧
      gwIsoPa_tmap S j hD hF hβ ha0 ha1 (a₀, v) = (0, v) := by
  have hW := gwIsoPa_mem_W ha0 (ha)
  have hD' : (a₀, v) ∈ gwIsoPa_D S j hD hF hβ ha0 ha1 :=
    ⟨hW, v, hv, fun x => by
      change gwIsoG_u β a₀ (gwIsoU_eta hD v)
        ((gwIsoPa_isoShape ha0 (ha) ha0 (ha)).φ x) = gwIsoG_u β a₀ (gwIsoU_eta hD v) x
      exact congrArg (gwIsoG_u β a₀ (gwIsoU_eta hD v)) (gwIsoPa_isoShape_self hF ha0 ha1 x)⟩
  refine ⟨hD', Prod.ext (gwIsoPa_shape_self a₀) ?_⟩
  obtain ⟨hW', hw, he⟩ := gwIsoPa_w_spec S j hD hF hβ ha0 ha1 hD'
  refine gwIsoPa_trans_w_unique S j hD hS hF hδ0 hβ ha0 ha1 hW'.1 hW'.2.1 hw hv fun x => ?_
  refine (he x).trans ?_
  change gwIsoG_u β a₀ (gwIsoU_eta hD v) x = gwIsoG_u β a₀ (gwIsoU_eta hD v)
    ((gwIsoPa_isoShape ha0 (ha) ha0 (ha)).φ x)
  exact (congrArg (gwIsoG_u β a₀ (gwIsoU_eta hD v)) (gwIsoPa_isoShape_self hF ha0 ha1 x)).symm

end Trans

end GWMemoir
