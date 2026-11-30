import GWMemoir.GwIsoLenUnif
import GWMemoir.GwIsoTransSet

/-!
# The transition set of the uniformizer over the core at the length of `Ψ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69)
and the set-up of Theorem 3.13 (p. 70), for the uniformizer `Ψ = gwIsoLF_unif` over the core of
`gwIsoLS_splicing` at the self-node, with group `ℤ/2 = {1, σ}` acting by
`σ ∗ (a, v) = (a, R v)`.  The arguments are those of `GWMemoir.GwIsoTransSet`.

* **`gwIsoLTS_trans_cases`**: every element `(q, φ, q')` of `M(Ψ, Ψ)` is either `(q, 1, q)` or
  `(q, Ψ(σ, q), σ ∗ q)` (`gwIsoLTS_mor_dom_zero`, `gwIsoLTS_mor_dom_ne`).
* **`gwIsoLTS_transSet`**: the pairs `(s(h), t(h))`, `h ∈ M(Ψ, Ψ)`, form the union of the graph
  of the identity and the graph of `(a, v) ↦ (a, R v)`.
* `gwIsoLTS_hat_eq`, `gwIsoLTS_hat_ne`: the two elements over a point coincide for no point.
* **`gwIsoLTS_isScDiffeo`**: the target map `(a, v) ↦ (a, g v)` of `q ↦ Ψ̂(g, q)` is an
  sc-diffeomorphism of `O`; `gwIsoLTS_ambient_isScSmooth`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

section Trans

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)
local notation "PF" => gwIsoLF_Psi om S j hD hS hF hδ0 hδ hβ
local notation "ACT" => gwIsoLF_act S j hD hF hδ0 hβ
local notation "MG" => gwIsoLF_morG om S j hD hS hF hδ0 hδ hβ
local notation "CC" => gwIsoLF_cat om S j hD hS hF hδ0 hδ hβ
local notation "PSI" => gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ

/-- `σ` as an element of the group of `Ψ`. -/
def gwIsoLTS_sig : (PSI).G := gwIsoTS_σ

local notation "SIG" => gwIsoLTS_sig om S j hD hS hF hδ0 hδ hβ

/-- **`g ∗ (a, v) = (a, g v)`** on the core. -/
lemma gwIsoLTS_smul_val (g : (PSI).G) (x : (PSI).O) :
    (g • x).down.1 = (x.down.1.1, gwIso_actG A S δ h0 hmono g.down 0 x.down.1.2) := rfl

lemma gwIsoLTS_sigma_sq (x : (PSI).O) : SIG • SIG • x = x := by
  rw [← mul_smul]
  have : SIG * SIG = 1 :=
    ULift.ext _ _ (by
      change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = 1
      rw [gwIso_one_add_one]
      rfl)
  rw [this, one_smul]

/-- The morphism of `Ψ̂(g, q)` is `Ψ(g, q)`. -/
lemma gwIsoLTS_hat_mor (g : (PSI).G) (x : (PSI).O) :
    ((PSI).hat (g, x)).mor.1 = MG g.down x.down := rfl

/-- **Every element of `M(Ψ, Ψ)` is `Ψ̂(g, s(h))`** for some `g ∈ ℤ/2`. -/
theorem gwIsoLTS_trans_eq_hat (h : (PSI).Trans (PSI)) : ∃ g, h = (PSI).hat (g, h.src) := by
  obtain ⟨⟨g, x⟩, hx⟩ := (PSI).hat_bijective.2 h
  have e : x = h.src := congrArg GroupoidStr.TransitionSet.src hx
  subst e
  exact ⟨g, hx.symm⟩

/-- **The transition set of `Ψ` with itself** (Proposition 3.12 at the self-node): every
`h = (q, φ, q') ∈ M(Ψ, Ψ)` is the unit `(q, 1, q)` or `(q, Ψ(σ, q), σ ∗ q)`. -/
theorem gwIsoLTS_trans_cases (h : (PSI).Trans (PSI)) :
    h = GroupoidStr.TransitionSet.unit h.src ∨ h = (PSI).hat (SIG, h.src) := by
  obtain ⟨g, hg⟩ := gwIsoLTS_trans_eq_hat om S j hD hS hF hδ0 hδ hβ h
  rcases gwIsoTS_G_cases g with rfl | rfl
  · left
    rw [hg]
    exact (PSI).hat_one _
  · exact Or.inr hg

/-- On `a = 0`, the domain map of `Ψ(g, q)` is `g` acting on `sphereNode` (`1` or `R`). -/
lemma gwIsoLTS_mor_dom_zero (g : Multiplicative (ZMod 2)) {q : KK} (h : q.1.1 = 0) :
    MG g q = ⟨_, _, gwIsoU_iso om S hD hS hF hδ0 hδ g q.1.2⟩ ∧
      ∀ y, (gwIsoU_iso om S hD hS hF hδ0 hδ g q.1.2).φ.φ y = gwIso_dom g y :=
  ⟨gwIsoLF_morG_zero om S j hD hS hF hδ0 hδ hβ g h, gwIsoU_dIso_apply g⟩

/-- On `a ≠ 0`, the domain map of `Ψ(g, q)` is `g_a` on `S_a` (`1` or `R_a`). -/
lemma gwIsoLTS_mor_dom_ne (g : Multiplicative (ZMod 2)) {q : KK} (h : q.1.1 ≠ 0) :
    MG g q = ⟨_, _, gwIsoG_iso om S hD hS hβ h (gwIsoLG_core_lt S j hD hF hδ0 hβ q.2) g q.1.2⟩ ∧
      (gwIsoG_iso om S hD hS hβ h (gwIsoLG_core_lt S j hD hF hδ0 hβ q.2) g q.1.2).φ =
        gwIsoT_dIso h (gwIsoLG_core_lt S j hD hF hδ0 hβ q.2) g :=
  ⟨gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ g h, rfl⟩

/-- **The transition set is the union of two graphs**: the pairs `(s(h), t(h))`,
`h ∈ M(Ψ, Ψ)`, are the pairs `(q, q)` and `(q, σ ∗ q)`, i.e. `(a, v) ↦ (a, v)` and
`(a, v) ↦ (a, R v)`. -/
theorem gwIsoLTS_transSet :
    {p : (PSI).O × (PSI).O | ∃ h : (PSI).Trans (PSI), h.src = p.1 ∧ h.tgt = p.2} =
      {p | p.2 = p.1} ∪ {p | p.2 = SIG • p.1} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨h, rfl, rfl⟩
    rcases gwIsoLTS_trans_cases om S j hD hS hF hδ0 hδ hβ h with e | e
    · left
      change h.tgt = h.src
      rw [e]
      rfl
    · right
      change h.tgt = SIG • h.src
      rw [e]
      rfl
  · rintro (e | e)
    · exact ⟨GroupoidStr.TransitionSet.unit x, rfl, e.symm⟩
    · exact ⟨(PSI).hat (SIG, x), rfl, e.symm⟩

/-- In coordinates: `t(h) = (a, v)` or `t(h) = (a, R v)` for `s(h) = (a, v)`. -/
theorem gwIsoLTS_trans_coord (h : (PSI).Trans (PSI)) :
    h.tgt.down.1.1 = h.src.down.1.1 ∧
      (h.tgt.down.1.2 = h.src.down.1.2 ∨
        h.tgt.down.1.2 = gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 h.src.down.1.2) := by
  rcases gwIsoLTS_trans_cases om S j hD hS hF hδ0 hδ hβ h with e | e
  · have : h.tgt = h.src := by rw [e]; rfl
    rw [this]
    exact ⟨rfl, Or.inl rfl⟩
  · have : h.tgt = SIG • h.src := by rw [e]; rfl
    rw [this]
    exact ⟨rfl, Or.inr rfl⟩

/-- **The two elements over `q` are distinct**, also at the fixed points of `σ`. -/
theorem gwIsoLTS_hat_ne (x : (PSI).O) :
    (PSI).hat (1, x) ≠ (PSI).hat (SIG, x) := fun h =>
  gwIsoTS_σ_ne_one (congrArg Prod.fst ((PSI).hat_bijective.1 h)).symm

lemma gwIsoLTS_hat_eq {g g' : (PSI).G} {x : (PSI).O} (h : (PSI).hat (g, x) = (PSI).hat (g', x)) :
    g = g' :=
  congrArg Prod.fst ((PSI).hat_bijective.1 h)

/-- **The target map of the germ `q ↦ Ψ̂(g, q)` is an sc-diffeomorphism of `O`**, with inverse
`q ↦ g⁻¹ ∗ q`. -/
theorem gwIsoLTS_isScDiffeo (g : (PSI).G) :
    (PSI).P.IsScDiffeoOn (PSI).P (fun q => ((PSI).hat (g, q)).tgt) (fun y => g⁻¹ • y) univ
      univ :=
  ⟨(PSI).smooth_smul g, (PSI).smooth_smul g⁻¹, mapsTo_univ _ _, mapsTo_univ _ _,
    fun y _ => inv_smul_smul g y, fun y _ => smul_inv_smul g y⟩

/-- The target map is the restriction of the sc-smooth map `(a, v) ↦ (a, g v)` of
`ℂ ⊕ H^{3,δ₀}_c`. -/
theorem gwIsoLTS_ambient_isScSmooth (g : (PSI).G) :
    IsScSmooth (univ : Set (((ScBanach.const ℂ).prod SE) 0)) (gwIsoF_actA S hD g.down) ∧
      ∀ x : (PSI).O, (((PSI).hat (g, x)).tgt).down.1 = gwIsoF_actA S hD g.down x.down.1 :=
  ⟨gwIsoF_act_isScSmooth S hD g.down, fun _ => rfl⟩

end Trans

end GWMemoir
