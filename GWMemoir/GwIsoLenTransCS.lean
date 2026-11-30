import GWMemoir.GwIsoLenTransSet
import GWMemoir.GwIsoLenFaith
import GWMemoir.GwIsoTransCS

/-!
# Core-smoothness and Theorem 3.13 for the uniformizer over the core at the length of `Ψ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness,
pp. 27–28) and Theorem 3.13 (p. 70), for the uniformizer `Ψ = gwIsoLF_unif` over the core of
`gwIsoLS_splicing` at the self-node, with isotropy `ℤ/2 = {1, σ}`, `σ ∗ (a, v) = (a, R v)`.
The reading of domain isomorphisms on the core `S² \ (D_x ∪ D_y)` (`gwIsoTC_coreMap`) and the
lemmas on `S²` are those of `GWMemoir.GwIsoTransCS`.

* **`gwIsoLTC_coreMap_morG`**: `Ψ(g, (a, v))` reads on the core as `g` acting on `S²`.
* **`gwIsoLTC_CS`**: core-smoothness, for every uniformizer construction on `gwIsoLF_cat`;
  **`gwIsoLTC_CS_hat`**: the germs `q ↦ Ψ̂(g, q)` are core-smooth on every open set.
* **`gwIsoLTC_germ_eventually_hat`**: a core-smooth germ with `s ∘ Φ = id` agrees near each
  point with `q ↦ Ψ̂(1, q)` or `q ↦ Ψ̂(σ, q)`.
* **`gwIsoLTC_theorem_3_13`**: Theorem 3.13 for `F(α) = {Ψ}` on `gwIsoLF_cat`.
* **`gwIsoLTC_open_not_unique`**: for `E ≠ 0` the openness of the domain alone does not single
  out the germ.
* `gwIsoLTC_witness`: for every `E ≠ 0`, `ω` and cut-off, all hypotheses hold, Theorem 3.13
  holds and the germ above exists.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

section Mor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)
local notation "MG" => gwIsoLF_morG om S j hD hS hF hδ0 hδ hβ

/-- **`Ψ(g, (a, v))` reads on the core as `g` acting on `S²`**, for `a = 0` (on `sphereNode`)
and for `a ≠ 0` (on `S_a`, `gwIsoT_dIso_core`). -/
theorem gwIsoLTC_coreMap_morG (g : Multiplicative (ZMod 2)) (q : KK) {z : S2}
    (hz : z ∈ gwIsoTC_core) : gwIsoTC_coreMap (MG g q) z = gwIso_dom g z := by
  by_cases h : q.1.1 = 0
  · rw [gwIsoLF_morG_zero om S j hD hS hF hδ0 hδ hβ g h]
    refine gwIsoTC_coreMap_eq (x := z) ⟨hz, Or.inl ⟨rfl, rfl⟩⟩
      ⟨gwIsoTC_dom_core g hz, Or.inl ⟨rfl, ?_⟩⟩
    exact gwIsoU_dIso_apply g z
  · rw [gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ g h]
    have hlt := gwIsoLG_core_lt S j hD hF hδ0 hβ q.2
    obtain ⟨hp, e⟩ := gwIsoT_dIso_core h hlt g ⟨z, hz⟩
    refine gwIsoTC_coreMap_eq (x := (Sum.inl ⟨z, hz⟩ : gwIsoT_Sa q.1.1))
      ⟨hz, Or.inr ⟨q.1.1, h, hlt, rfl, rfl⟩⟩ ⟨hp, Or.inr ⟨q.1.1, h, hlt, rfl, ?_⟩⟩
    exact e

end Mor

/-! ## 1. Core-smoothness and Theorem 3.13 -/

section Thm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "CC" => gwIsoLF_cat om S j hD hS hF hδ0 hδ hβ
local notation "PSI" => gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ
local notation "UC" => gwIsoLF_UC om S j hD hS hF hδ0 hδ hβ
local notation "SIG" => gwIsoLTS_sig om S j hD hS hF hδ0 hδ hβ

/-- **Core-smoothness** (memoir pp. 27–28) for a uniformizer construction on `gwIsoLF_cat`: the
domain isomorphisms of a germ `q ↦ Φ(q)`, read on the core, form an sc-smooth family
`(q, z) ↦ φ_q(z)` on `V × (S² \ (D_x ∪ D_y))`. -/
def gwIsoLTC_CS (U : (CC).UniformizerConstruction) : CSPred U := fun Ψ _ Φ V =>
  letI := MPolyfold.paracompactSpace_prod Ψ.1.P gwIsoTC_S2Poly
  (Ψ.1.P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoTC_S2Poly
    (fun x => gwIsoTC_coreMap (Φ x.1).mor.1 x.2) (V ×ˢ gwIsoTC_core)

/-- `Ψ` as a member of its uniformizer construction. -/
abbrev gwIsoLTC_unif : (UC).Unif :=
  ⟨PSI, gwIsoLF_center om S j hD hS hF hδ0 hδ hβ, mem_singleton _⟩

/-- **The germs `q ↦ Ψ̂(g, q)` are core-smooth** on every open set: on the core they read as
`(q, z) ↦ g z`. -/
theorem gwIsoLTC_CS_hat (Ψ : (UC).Unif) (g : Ψ.1.G) {V : Set Ψ.1.O} (hV : IsOpen V) :
    gwIsoLTC_CS om S j hD hS hF hδ0 hδ hβ UC Ψ Ψ (fun q => Ψ.1.hat (g, q)) V := by
  obtain ⟨Ψ, α, hΨ⟩ := Ψ
  obtain rfl : Ψ = PSI := hΨ
  let _ := MPolyfold.paracompactSpace_prod (PSI).P gwIsoTC_S2Poly
  have hsm : ((PSI).P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoTC_S2Poly
      (gwIso_dom g.down ∘ Prod.snd) (V ×ˢ gwIsoTC_core) :=
    (MPolyfold.IsScSmoothMap.comp (gwIsoTC_dom_isScSmooth g.down)
      (MPolyfold.isScSmoothMap_snd (PSI).P gwIsoTC_S2Poly)).mono
      (hV.prod gwIsoTC_isOpen_core) (subset_univ _)
  refine hsm.congr fun x hx => ?_
  exact (gwIsoLTC_coreMap_morG om S j hD hS hF hδ0 hδ hβ g.down x.1.down hx.2).symm

/-- **A core-smooth germ is locally one of the two germs `q ↦ Ψ̂(g, q)`**: if `s ∘ Φ = id` on
the open set `V` and `Φ(q₀) = Ψ̂(g₀, q₀)`, then `Φ(q) = Ψ̂(g₀, q)` near `q₀`. The value
`φ_q(e₁)` is `e₁` or `R e₁ ≠ e₁` and depends continuously on `q`. -/
theorem gwIsoLTC_germ_eventually_hat (Ψ : (UC).Unif) {Φ : Ψ.1.O → Ψ.1.Trans Ψ.1}
    {V : Set Ψ.1.O} (hV : IsOpen V) (hs : ∀ q ∈ V, (Φ q).src = q)
    (hCS : gwIsoLTC_CS om S j hD hS hF hδ0 hδ hβ UC Ψ Ψ Φ V) {q₀ : Ψ.1.O} (hq₀ : q₀ ∈ V)
    {g₀ : Ψ.1.G} (h₀ : Φ q₀ = Ψ.1.hat (g₀, q₀)) :
    ∃ W : Set Ψ.1.O, IsOpen W ∧ q₀ ∈ W ∧ W ⊆ V ∧ ∀ q ∈ W, Φ q = Ψ.1.hat (g₀, q) := by
  obtain ⟨Ψ, α, hΨ⟩ := Ψ
  obtain rfl : Ψ = PSI := hΨ
  let _ := MPolyfold.paracompactSpace_prod (PSI).P gwIsoTC_S2Poly
  set f : (PSI).O → S2 := fun q => gwIsoTC_coreMap (Φ q).mor.1 (pt 1) with hf_def
  have hf : ContinuousOn f V :=
    hCS.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun q hq => ⟨hq, gwIsoTC_pt1_core⟩
  have hval : ∀ q (g : (PSI).G), Φ q = (PSI).hat (g, q) → f q = gwIso_dom g.down (pt 1) := by
    intro q g hg
    rw [hf_def]
    dsimp only
    rw [hg]
    exact gwIsoLTC_coreMap_morG om S j hD hS hF hδ0 hδ hβ g.down q.down gwIsoTC_pt1_core
  set w := gwIso_dom g₀.down (pt 1)
  refine ⟨V ∩ f ⁻¹' {gwIso_R w}ᶜ, hf.isOpen_inter_preimage hV isOpen_compl_singleton,
    ⟨hq₀, ?_⟩, inter_subset_left, ?_⟩
  · change f q₀ ≠ gwIso_R w
    rw [hval q₀ g₀ h₀]
    exact (gwIsoTC_R_dom_ne g₀).symm
  · rintro q ⟨hq, hqf⟩
    obtain ⟨g, hg⟩ := gwIsoLTS_trans_eq_hat om S j hD hS hF hδ0 hδ hβ (Φ q)
    rw [hs q hq] at hg
    rcases gwIsoTC_dom_eq_or g g₀ with e | e
    · rw [hg, e]
    · exact absurd ((hval q g hg).trans e) hqf

/-- **Memoir Theorem 3.13 at the self-node**: every `h ∈ M(Ψ, Ψ)` extends to a core-smooth
transition germ, namely `q ↦ Ψ̂(g, q)` with `h = Ψ̂(g, s(h))`, and two core-smooth germs
through `h` agree near `s(h)`. -/
theorem gwIsoLTC_thm313 : Thm313 UC (gwIsoLTC_CS om S j hD hS hF hδ0 hδ hβ UC) := by
  intro Ψ Ψ' h
  obtain ⟨Ψ, α, hΨ⟩ := Ψ
  obtain rfl : Ψ = PSI := hΨ
  obtain ⟨Ψ', α', hΨ'⟩ := Ψ'
  obtain rfl : Ψ' = PSI := hΨ'
  obtain ⟨g₀, hg₀⟩ := gwIsoLTS_trans_eq_hat om S j hD hS hF hδ0 hδ hβ h
  refine ⟨⟨univ, fun q => (PSI).hat (g₀, q), isOpen_univ, mem_univ _, hg₀.symm,
    fun q _ => rfl, ⟨fun y => g₀⁻¹ • y, ?_⟩,
    gwIsoLTC_CS_hat om S j hD hS hF hδ0 hδ hβ ⟨PSI, α, mem_singleton _⟩ g₀ isOpen_univ⟩, ?_⟩
  · have hs := gwIsoLTS_isScDiffeo om S j hD hS hF hδ0 hδ hβ g₀
    rw [hs.image_eq]
    exact hs
  · intro V₁ Φ₁ V₂ Φ₂ h₁ h₂
    obtain ⟨W₁, hW₁, hq₁, hW₁V, hE₁⟩ := gwIsoLTC_germ_eventually_hat om S j hD hS hF hδ0 hδ hβ
      ⟨PSI, α, mem_singleton _⟩ h₁.1 h₁.2.2.2.1 h₁.2.2.2.2.2 h₁.2.1 (h₁.2.2.1.trans hg₀)
    obtain ⟨W₂, hW₂, hq₂, hW₂V, hE₂⟩ := gwIsoLTC_germ_eventually_hat om S j hD hS hF hδ0 hδ hβ
      ⟨PSI, α, mem_singleton _⟩ h₂.1 h₂.2.2.2.1 h₂.2.2.2.2.2 h₂.2.1 (h₂.2.2.1.trans hg₀)
    exact ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hq₁, hq₂⟩, inter_subset_inter hW₁V hW₂V,
      fun q hq => (hE₁ q hq.1).trans (hE₂ q hq.2).symm⟩

/-- **Theorem 3.13** in the form of `GWMemoir.Skeleton`. -/
theorem gwIsoLTC_theorem_3_13 : Theorem_3_13 UC (gwIsoLTC_CS om S j hD hS hF hδ0 hδ hβ UC) :=
  (theorem_3_13_iff _ _).2 (gwIsoLTC_thm313 om S j hD hS hF hδ0 hδ hβ)

/-! ## 2. The openness of `V` alone does not give uniqueness -/

include hS hδ in
/-- **For `E ≠ 0`, uniqueness in Theorem 3.13 needs core-smoothness.** The germ `Φ` with
`Φ(q) = Ψ̂(σ, q)` on the fixed points of `σ` and `Φ(q) = Ψ̂(1, q)` elsewhere satisfies every
clause of a transition germ through `Ψ̂(σ, 0)` with "`V` is open" in place of core-smoothness,
as does `q ↦ Ψ̂(σ, q)`; the two agree on no neighbourhood of the centre `0` (local faithfulness),
and `Φ` is not core-smooth. -/
theorem gwIsoLTC_open_not_unique [Nontrivial E] :
    ∃ Φ : (PSI).O → (PSI).Trans (PSI),
      TransGerm UC (fun _ _ _ V => IsOpen V) (gwIsoLTC_unif om S j hD hS hF hδ0 hδ hβ)
        (gwIsoLTC_unif om S j hD hS hF hδ0 hδ hβ)
        ((PSI).hat (SIG, gwIsoLF_zero S j hD hF hδ0 hβ)) univ Φ ∧
      TransGerm UC (fun _ _ _ V => IsOpen V) (gwIsoLTC_unif om S j hD hS hF hδ0 hδ hβ)
        (gwIsoLTC_unif om S j hD hS hF hδ0 hδ hβ)
        ((PSI).hat (SIG, gwIsoLF_zero S j hD hF hδ0 hβ)) univ (fun q => (PSI).hat (SIG, q)) ∧
      (∀ W : Set (PSI).O, IsOpen W → gwIsoLF_zero S j hD hF hδ0 hβ ∈ W →
        ¬ EqOn Φ (fun q => (PSI).hat (SIG, q)) W) ∧
      ¬ gwIsoLTC_CS om S j hD hS hF hδ0 hδ hβ UC (gwIsoLTC_unif om S j hD hS hF hδ0 hδ hβ)
        (gwIsoLTC_unif om S j hD hS hF hδ0 hδ hβ) Φ univ := by
  classical
  set z : (PSI).O := gwIsoLF_zero S j hD hF hδ0 hβ
  have hz : SIG • z = z := ULift.ext _ _ (Subtype.ext (Prod.ext rfl (map_zero _)))
  let Φ : (PSI).O → (PSI).Trans (PSI) := fun q =>
    if SIG • q = q then (PSI).hat (SIG, q) else (PSI).hat (1, q)
  have hsrc : ∀ q, (Φ q).src = q := fun q => by
    simp only [Φ]
    split_ifs <;> rfl
  have htgt : ∀ q, (Φ q).tgt = q := fun q => by
    simp only [Φ]
    split_ifs with h
    · exact h
    · exact one_smul _ q
  have hΦz : Φ z = (PSI).hat (SIG, z) := if_pos hz
  have hne : ∀ W : Set (PSI).O, IsOpen W → z ∈ W →
      ¬ EqOn Φ (fun q => (PSI).hat (SIG, q)) W := by
    intro W hW hzW hE
    have hfix : ∀ q ∈ W, SIG • q = q := fun q hq => by
      by_contra h
      have e := hE hq
      simp only [Φ, if_neg h] at e
      exact gwIsoLTS_hat_ne om S j hD hS hF hδ0 hδ hβ q e
    exact gwIsoTS_σ_ne_one (gwIsoLF_isLocallyFaithful om S j hD hS hF hδ0 hδ hβ SIG z
      (Filter.mem_of_superset (hW.mem_nhds hzW) hfix))
  have hid : (fun q => (Φ q).tgt) = id := funext htgt
  have hs := gwIsoLTS_isScDiffeo om S j hD hS hF hδ0 hδ hβ SIG
  refine ⟨Φ, ⟨isOpen_univ, mem_univ _, hΦz, fun q _ => hsrc q, ⟨id, ?_⟩, isOpen_univ⟩,
    ⟨isOpen_univ, mem_univ _, rfl, fun _ _ => rfl, ⟨fun y => SIG⁻¹ • y, ?_⟩, isOpen_univ⟩, hne,
    fun hCS => ?_⟩
  · rw [hid, image_id]
    exact ⟨MPolyfold.isScSmoothMap_id, MPolyfold.isScSmoothMap_id, mapsTo_univ _ _,
      mapsTo_univ _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [hs.image_eq]
    exact hs
  · obtain ⟨W, hW, hzW, -, hE⟩ := gwIsoLTC_germ_eventually_hat om S j hD hS hF hδ0 hδ hβ
      (gwIsoLTC_unif om S j hD hS hF hδ0 hδ hβ) isOpen_univ (fun q _ => hsrc q) hCS
      (mem_univ z) hΦz
    exact hne W hW hzW fun q hq => hE q hq

end Thm

/-! ## 3. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness**: for every `E ≠ 0`, every symplectic form and every cut-off there are an atlas,
an `R`-symmetry, a neck and weights with all hypotheses; Theorem 3.13 holds for the
uniformizer at the self-node with core-smoothness, and `σ` moves a point of the core (so the
transition set has two distinct graphs, and `gwIsoLTC_open_not_unique` applies). -/
theorem gwIsoLTC_witness [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ}
    (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A),
      Theorem_3_13 (gwIsoLF_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ)
        (gwIsoLTC_CS om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
          (gwIsoLF_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ)) ∧
      ∃ q : (gwIsoLF_unif om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ).O,
        gwIsoLTS_sig om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ • q ≠ q := by
  obtain ⟨A, S, j, hD, hS, hF, -, -, ⟨g, q, hg, hq, -⟩, -, -⟩ := gwIsoLF_witness om hβ
  refine ⟨A, S, j, hD, hS, hF, gwIsoLTC_theorem_3_13 om S j hD hS hF _ _ hβ, q, ?_⟩
  rcases gwIsoTS_G_cases g with rfl | rfl
  · exact absurd rfl hg
  · exact hq

end Witness

end GWMemoir
