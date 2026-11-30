import GWMemoir.GwIsoFullUnif

/-!
# The transition set of the uniformizer at the self-node with itself

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69)
and the set-up of Theorem 3.13 (p. 70), for the uniformizer `Ψ = gwIsoF_unif` over the full
core `O = {(a, v) : |a| < a₁, π_a v = v}` at the self-node `sphereNode`, with group
`ℤ/2 = {1, σ}` acting by `σ ∗ (a, v) = (a, R v)`.

* `gwIsoTS_smul_val`: `g ∗ (a, v) = (a, g v)` on the core.
* `gwIsoTS_G_cases`: `ℤ/2 = {1, σ}`; `gwIsoTS_sigma_sq`: `σ ∗ σ ∗ q = q`.
* **`gwIsoTS_trans_cases`**: every element `(q, φ, q')` of `M(Ψ, Ψ)` is either
  `(q, 1, q)` or `(q, Ψ(σ, q), σ ∗ q)`; the domain map of `Ψ(σ, q)` is `R` on `sphereNode`
  for `a = 0` and `R_a` on `S_a` for `a ≠ 0` (`gwIsoTS_mor_dom_zero`, `gwIsoTS_mor_dom_ne`).
  The proof is fullness of `Ψ` (`gwIsoF_full_aux`), which rests on `Aut(S_a) = {1, R_a}`
  (`gwIsoF_aut_cases`) and on `S_a` determining `a` (`gwIsoF_surf_eq`).
* **`gwIsoTS_transSet`**: the set of pairs `(s(h), t(h))`, `h ∈ M(Ψ, Ψ)`, is the union of the
  graph of the identity and the graph of `(a, v) ↦ (a, R v)`.
* `gwIsoTS_hat_eq`, `gwIsoTS_hat_ne`: the two elements over a point `q` coincide for no `q`
  (faithfulness), also at the fixed points of `σ`, where the two graphs meet.
* **`gwIsoTS_isScDiffeo`**: the target map `(a, v) ↦ (a, g v)` of the germ
  `q ↦ Ψ̂(g, q)` is an sc-diffeomorphism of `O`, its own inverse;
  `gwIsoTS_ambient_isScSmooth`: it is the restriction of the sc-smooth map
  `(a, v) ↦ (a, g v)` of `ℂ ⊕ H^{3,δ₀}_c`.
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
local notation "KK" => ScSplicing.core (gwIsoKS_splicing S j hβ hF hD hδ0)
local notation "PF" => gwIsoF_Psi om S j hD hS hF hδ0 hδ hβ
local notation "ACT" => gwIsoF_act S j hD hF hδ0 hβ
local notation "MG" => gwIsoF_morG om S j hD hS hF hδ0 hδ hβ
local notation "CC" => gwIsoF_cat om S j hD hS hF hδ0 hδ hβ
local notation "PSI" => gwIsoF_unif om S j hD hS hF hδ0 hδ hβ

/-- The non-trivial element `σ` of `ℤ/2`. -/
abbrev gwIsoTS_σ : GwIsoUG := ULift.up (Multiplicative.ofAdd 1)

lemma gwIsoTS_σ_ne_one : gwIsoTS_σ ≠ 1 := fun h =>
  gwIso_one_ne_zero (congrArg (fun g : GwIsoUG => Multiplicative.toAdd g.down) h)

/-- `σ` as an element of the group of `Ψ`. -/
def gwIsoTS_sig : (PSI).G := gwIsoTS_σ

local notation "SIG" => gwIsoTS_sig om S j hD hS hF hδ0 hδ hβ

/-- `ℤ/2 = {1, σ}`. -/
lemma gwIsoTS_G_cases (g : GwIsoUG) : g = 1 ∨ g = gwIsoTS_σ := by
  obtain ⟨g⟩ := g
  rcases gwIso_zmod2 (Multiplicative.toAdd g) with h | h
  · left
    exact ULift.ext _ _ (by rw [← ofAdd_toAdd g, h]; rfl)
  · right
    exact ULift.ext _ _ (by rw [← ofAdd_toAdd g, h])

/-- **`g ∗ (a, v) = (a, g v)`** on the core. -/
lemma gwIsoTS_smul_val (g : (PSI).G) (x : (PSI).O) :
    (g • x).down.1 = (x.down.1.1, gwIso_actG A S δ h0 hmono g.down 0 x.down.1.2) := rfl

lemma gwIsoTS_sigma_sq (x : (PSI).O) : SIG • SIG • x = x := by
  rw [← mul_smul]
  have : SIG * SIG = 1 :=
    ULift.ext _ _ (by
      change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = 1
      rw [gwIso_one_add_one]
      rfl)
  rw [this, one_smul]

/-- The morphism of `Ψ̂(g, q)` is `Ψ(g, q)`. -/
lemma gwIsoTS_hat_mor (g : (PSI).G) (x : (PSI).O) :
    ((PSI).hat (g, x)).mor.1 = MG g.down x.down := rfl

/-- **Every element of `M(Ψ, Ψ)` is `Ψ̂(g, s(h))`** for some `g ∈ ℤ/2`. -/
theorem gwIsoTS_trans_eq_hat (h : (PSI).Trans (PSI)) : ∃ g, h = (PSI).hat (g, h.src) := by
  obtain ⟨⟨g, x⟩, hx⟩ := (PSI).hat_bijective.2 h
  have e : x = h.src := congrArg GroupoidStr.TransitionSet.src hx
  subst e
  exact ⟨g, hx.symm⟩

/-- **The transition set of `Ψ` with itself** (Proposition 3.12 at the self-node): every
`h = (q, φ, q') ∈ M(Ψ, Ψ)` is the unit `(q, 1, q)` or `(q, Ψ(σ, q), σ ∗ q)`. -/
theorem gwIsoTS_trans_cases (h : (PSI).Trans (PSI)) :
    h = GroupoidStr.TransitionSet.unit h.src ∨ h = (PSI).hat (SIG, h.src) := by
  obtain ⟨g, hg⟩ := gwIsoTS_trans_eq_hat om S j hD hS hF hδ0 hδ hβ h
  rcases gwIsoTS_G_cases g with rfl | rfl
  · left
    rw [hg]
    exact (PSI).hat_one _
  · exact Or.inr hg

/-- On `a = 0`, the domain map of `Ψ(g, q)` is `g` acting on `sphereNode` (`1` or `R`). -/
lemma gwIsoTS_mor_dom_zero (g : Multiplicative (ZMod 2)) {q : KK} (h : q.1.1 = 0) :
    MG g q = ⟨_, _, gwIsoU_iso om S hD hS hF hδ0 hδ g q.1.2⟩ ∧
      ∀ y, (gwIsoU_iso om S hD hS hF hδ0 hδ g q.1.2).φ.φ y = gwIso_dom g y :=
  ⟨gwIsoF_morG_zero om S j hD hS hF hδ0 hδ hβ g h, gwIsoU_dIso_apply g⟩

/-- On `a ≠ 0`, the domain map of `Ψ(g, q)` is `g_a` on `S_a` (`1` or `R_a`). -/
lemma gwIsoTS_mor_dom_ne (g : Multiplicative (ZMod 2)) {q : KK} (h : q.1.1 ≠ 0) :
    MG g q = ⟨_, _, gwIsoG_iso om S hD hS hβ h (gwIsoG_core_lt S j hD hF hδ0 hβ q.2) g q.1.2⟩ ∧
      (gwIsoG_iso om S hD hS hβ h (gwIsoG_core_lt S j hD hF hδ0 hβ q.2) g q.1.2).φ =
        gwIsoT_dIso h (gwIsoG_core_lt S j hD hF hδ0 hβ q.2) g :=
  ⟨gwIsoF_morG_ne om S j hD hS hF hδ0 hδ hβ g h, rfl⟩

/-- **The transition set is the union of two graphs**: the pairs `(s(h), t(h))`,
`h ∈ M(Ψ, Ψ)`, are the pairs `(q, q)` and `(q, σ ∗ q)`, i.e. `(a, v) ↦ (a, v)` and
`(a, v) ↦ (a, R v)`. -/
theorem gwIsoTS_transSet :
    {p : (PSI).O × (PSI).O | ∃ h : (PSI).Trans (PSI), h.src = p.1 ∧ h.tgt = p.2} =
      {p | p.2 = p.1} ∪ {p | p.2 = SIG • p.1} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨h, rfl, rfl⟩
    rcases gwIsoTS_trans_cases om S j hD hS hF hδ0 hδ hβ h with e | e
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
theorem gwIsoTS_trans_coord (h : (PSI).Trans (PSI)) :
    h.tgt.down.1.1 = h.src.down.1.1 ∧
      (h.tgt.down.1.2 = h.src.down.1.2 ∨
        h.tgt.down.1.2 = gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 h.src.down.1.2) := by
  rcases gwIsoTS_trans_cases om S j hD hS hF hδ0 hδ hβ h with e | e
  · have : h.tgt = h.src := by rw [e]; rfl
    rw [this]
    exact ⟨rfl, Or.inl rfl⟩
  · have : h.tgt = SIG • h.src := by rw [e]; rfl
    rw [this]
    exact ⟨rfl, Or.inr rfl⟩

/-- **The two elements over `q` are distinct**, also at the fixed points of `σ`. -/
theorem gwIsoTS_hat_ne (x : (PSI).O) :
    (PSI).hat (1, x) ≠ (PSI).hat (SIG, x) := fun h =>
  gwIsoTS_σ_ne_one (congrArg Prod.fst ((PSI).hat_bijective.1 h)).symm

lemma gwIsoTS_hat_eq {g g' : (PSI).G} {x : (PSI).O} (h : (PSI).hat (g, x) = (PSI).hat (g', x)) :
    g = g' :=
  congrArg Prod.fst ((PSI).hat_bijective.1 h)

/-- **The target map of the germ `q ↦ Ψ̂(g, q)` is an sc-diffeomorphism of `O`**, with inverse
`q ↦ g⁻¹ ∗ q`. -/
theorem gwIsoTS_isScDiffeo (g : (PSI).G) :
    (PSI).P.IsScDiffeoOn (PSI).P (fun q => ((PSI).hat (g, q)).tgt) (fun y => g⁻¹ • y) univ
      univ :=
  ⟨(PSI).smooth_smul g, (PSI).smooth_smul g⁻¹, mapsTo_univ _ _, mapsTo_univ _ _,
    fun y _ => inv_smul_smul g y, fun y _ => smul_inv_smul g y⟩

/-- The target map is the restriction of the sc-smooth map `(a, v) ↦ (a, g v)` of
`ℂ ⊕ H^{3,δ₀}_c`. -/
theorem gwIsoTS_ambient_isScSmooth (g : (PSI).G) :
    IsScSmooth (univ : Set (((ScBanach.const ℂ).prod SE) 0)) (gwIsoF_actA S hD g.down) ∧
      ∀ x : (PSI).O, (((PSI).hat (g, x)).tgt).down.1 = gwIsoF_actA S hD g.down x.down.1 :=
  ⟨gwIsoF_act_isScSmooth S hD g.down, fun _ => rfl⟩

end Trans

end GWMemoir
