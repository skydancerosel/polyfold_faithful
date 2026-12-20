import GWMemoir.P1NN89

/-!
# Two ghost-bubble charts of one stratum: the main-sphere part on a general input space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.p1nf4_out_moved` and `GWMemoir.p1nf4_main_rep_new` take the input `x ∈ E_{u₀}` both as
the section `η_x` and as the argument of the parameter map `κ_f`.  For the transversal part over
`a ≠ 0` the input is a pair `(a, x)` and the parameter `κ = (a′(a, Z v), v)` of
`GWMemoir.p1nexPar` depends on `a`.  Here the input runs over any sc-Banach space `S`, with the
section given by an sc-smooth `σ : S → E_{u₀}` (for `S = ℂ ⊕ E_{u₀}`, the second component):

* `p1nf4_moved_comp_on`: `s ↦ X(κ_f s, σ s)` is sc-smooth on `{s ∈ U, κ_f s ∈ B}`;
* **`p1nf4_out_moved_on`**: the output of the composition operator along `s ↦ (κ_f s, σ s)`;
* **`p1nf4_main_moved_on`**, **`p1nf4_main_rep_new_on`**: an sc-smooth `W` on
  `{s ∈ U, κ_f s ∈ B}` into the blocks of `p1NAtlas` representing `χ η'_s(inl ·) ⊔ 0` for the new
  section `η'_s` of the transition with a domain map equal to `M_{p(κ_f s)}` on the support of `χ`;
* `p1nf4_snd_witness`: `σ = snd` on `ℂ ⊕ E` is continuous and sc-smooth.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam isScFam_const famDom famMap isScDomain_famDom)

noncomputable section

namespace GWMemoir

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

section On

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **Composition along `s ↦ (κ_f s, σ s)`**: for `X` sc-smooth on `{κ ∈ B}`, `κ_f` continuous
and sc-smooth and `σ` sc-smooth on an open `U ⊆ S`, `s ↦ X(κ_f s, σ s)` is sc-smooth on the open
set `{s ∈ U, κ_f s ∈ B}`. -/
theorem p1nf4_moved_comp_on {S Z : ScBanach} {B : Set Pa} (hBo : IsOpen B)
    {X : ((ScBanach.const Pa).prod EU) 0 → Z 0} (hXs : IsScSmooth (famDom EU B) X)
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → EU 0}
    (hσs : IsScSmooth U σ) :
    IsOpen {s : S 0 | s ∈ U ∧ κf s ∈ B} ∧
      IsScSmooth {s : S 0 | s ∈ U ∧ κf s ∈ B}
        (fun s => X ((κf s : (ScBanach.const Pa) 0), σ s)) := by
  set V : Set (S 0) := {s | s ∈ U ∧ κf s ∈ B} with hVdef
  have hVo : IsOpen V := hκc.isOpen_inter_preimage hUo hBo
  have hVd : IsScDomain S V := p1nsi_isScDomain hVo
  have hk : IsScSmooth (F := ScBanach.const Pa) V κf :=
    IsScSmooth.of_subset hVd (fun x hx => hx.1) hκs
  have hs : IsScSmooth V σ := IsScSmooth.of_subset hVd (fun x hx => hx.1) hσs
  set ι : S 0 → ((ScBanach.const Pa).prod EU) 0 := scPair κf σ with hιdef
  have hι : IsScSmooth V ι := IsScSmooth.scPair hVd hk hs
  exact ⟨hVo, IsScSmooth.comp hVd (isScDomain_famDom hBo) hXs hι fun x hx => hx.2⟩

variable (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {Λ : Set Pa} (hΛ : IsOpen Λ) {cf : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)

include hG h1 hΛ hcf in
/-- **`GWMemoir.p1nf4_out_moved` on a general input space**: along `s ↦ (κ_f s, σ s)`, an
sc-smooth `Y` on `V = {s ∈ U, κ_f s ∈ B}` into the blocks of the atlas of `S²` such that, where
`ρ = 1` at the parameter and the margin holds, `Y(s)` represents `y ↦ ex_y⁻¹(g(N K(y)))`,
`K = p1nf4Kq` at `(κ_f s, σ s)`. -/
theorem p1nf4_out_moved_on {S : ScBanach} (GB : GlueData (p1nsCst E3 As)) {gf : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) {ρ : (Fin (Module.finrank ℝ Pa) → ℝ) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1nf4LamU Λ) {m : ℝ} (hm : 0 < m)
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → EU 0}
    (hσs : IsScSmooth U σ) {x₀ : S 0} (hx₀ : κf x₀ ∈ Λ) :
    ∃ B : Set Pa, IsOpen B ∧ κf x₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ Y : S 0 → (blocks As δs h0s hmonos) 0,
        IsOpen {x : S 0 | x ∈ U ∧ κf x ∈ B} ∧
        IsScSmooth {x : S 0 | x ∈ U ∧ κf x ∈ B} Y ∧
        ∀ x : S 0, x ∈ U → κf x ∈ B → ρ (p1nf4Enc (κf x)) = 1 →
          (∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
            ((gf (retr (p1nf4Kq hA δ h0 hmono hD cf (κf x, σ x) y)) : S2) : E3)) →
          IsRep (fun y : sphere3.S =>
            p1NLocInv y (gf (retr (p1nf4Kq hA δ h0 hmono hD cf (κf x, σ x) y)))) (Y x) := by
  have hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => p1nf4Mu cf q.1 q.2) (κ, y) :=
    fun κ hκ y => contMDiffAt_p1nf4Mu hcf hκ y
  obtain ⟨B, hBo, hB₀, hBΛ, X, hXs, hXr⟩ := p1nf4_exists_inputs hA δ h0 hmono hD hG h1 As δs h0s
    hmonos hΛ hcf hx₀
  set g := p1nf4Coef (N := fun κ y => p1nf4Mu cf κ y) As hNf hg hρ hρs hm
  have hd := isScDomain_famDom (X := EU) hBo
  have hSX : IsScSmooth (famDom EU B) (fun q => p1nsSB GB δs h0s hmonos g 0 (X q)) :=
    IsScSmooth.comp hd (isScDomain_univ _) (isScSmooth_p1nsSB GB δs h0s hmonos g isOpen_univ)
      hXs (mapsTo_univ _ _)
  obtain ⟨hVo, hVs⟩ := p1nf4_moved_comp_on hA δ h0 hmono hD hBo hSX hUo hκc hκs hσs
  refine ⟨B, hBo, hB₀, hBΛ, _, hVo, hVs, fun x hx hxB hρ1 hmar => ?_⟩
  obtain ⟨hXl, hX1, hX2, -⟩ := hXr (κf x, σ x) hxB
  have hK := fun y => norm_p1nf4KE_act hA δ h0 hmono hD (cf := cf) (κf x, σ x) y
  refine p1nf4_SB_isRep (N := fun κ y => p1nf4Mu cf κ y) (κ := κf x)
    (Af := p1nf4Aq hA δ h0 hmono hD cf (κf x, σ x))
    (Zf := p1nf4Zq hA δ h0 hmono hD cf p1nnPhiB (κf x, σ x))
    (X := X (κf x, σ x)) GB hNf hg hρ hρs hm hXl hX1 hX2 hρ1 ?_ ?_
  · have t1 : ((κf x, σ x) : ((ScBanach.const Pa).prod EU) 0).1 = κf x := rfl
    have t2 : ∀ y, p1nf4Mu cf ((κf x, σ x) : ((ScBanach.const Pa).prod EU) 0).1 y =
        p1nf4Mu cf (κf x) y := fun y => by rw [t1]
    intro y
    rw [← t2 y]
    exact hK y
  · exact hmar

include hG h1 δs h0s hmonos hΛ hcf in
/-- **`GWMemoir.p1nf4_main_moved` on a general input space**: an sc-smooth `W` on
`V = {s ∈ U, κ_f s ∈ B}` into the blocks of `p1NAtlas` such that, where `ρ = 1` at the parameter
and the margin holds, `W(s)` represents `χ ex⁻¹(g(N K)) ⊔ 0`, `K` at `(κ_f s, σ s)`. -/
theorem p1nf4_main_moved_on {S : ScBanach} (GB : GlueData (p1nsCst E3 As)) {gf : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) {ρ : (Fin (Module.finrank ℝ Pa) → ℝ) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1nf4LamU Λ) {m : ℝ} (hm : 0 < m)
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → EU 0}
    (hσs : IsScSmooth U σ) {x₀ : S 0} (hx₀ : κf x₀ ∈ Λ)
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0)
    (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1) :
    ∃ B : Set Pa, IsOpen B ∧ κf x₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ W : S 0 → (blocks (p1NAtlas A hA) δ h0 hmono) 0,
        IsOpen {x : S 0 | x ∈ U ∧ κf x ∈ B} ∧
        IsScSmooth {x : S 0 | x ∈ U ∧ κf x ∈ B} W ∧
        ∀ x : S 0, x ∈ U → κf x ∈ B → ρ (p1nf4Enc (κf x)) = 1 →
          (∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
            ((gf (retr (p1nf4Kq hA δ h0 hmono hD cf (κf x, σ x) y)) : S2) : E3)) →
          IsRep (A := p1NAtlas A hA) (p1nseF0 (fun y => χ y • p1NLocInv y
            (gf (retr (p1nf4Kq hA δ h0 hmono hD cf (κf x, σ x) y))))) (W x) := by
  obtain ⟨B, hBo, hB₀, hBΛ, Y, hVo, hVs, hY⟩ := p1nf4_out_moved_on hA δ h0 hmono hD hG h1
    (δs := δs) (h0s := h0s) (hmonos := hmonos) hΛ hcf GB hg hρ hρs hm hUo hκc hκs hσs hx₀
  exact ⟨B, hBo, hB₀, hBΛ, fun x => p1nnMain hA δ h0 hmono As δs h0s hmonos χ hχ 0 (Y x), hVo,
    isScSmooth_p1nnMain hA δ h0 hmono As δs h0s hmonos χ hχ hVo hVs,
    fun x hx hxB hρ1 hmar => p1nnMain_isRep hA δ h0 hmono As δs h0s hmonos χ hχ h1 hχ1
      (hY x hx hxB hρ1 hmar)⟩

include hG h1 δs h0s hmonos hΛ hcf in
/-- **`GWMemoir.p1nf4_main_rep_new` on a general input space**: at every `s ∈ V` with `ρ = 1` at
the parameter and the margin, `W(s)` represents `χ η'_s(inl ·) ⊔ 0` for every `η'_s` given by the
formula of the transition from the section `η_{σ s}` with a domain map equal to `M_{p(κ_f s)}` on
the support of `χ`, where the height of `M_{p(κ_f s)} y` is at most `h₁`. -/
theorem p1nf4_main_rep_new_on {S : ScBanach} (GB : GlueData (p1nsCst E3 As)) {gf : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) {ρ : (Fin (Module.finrank ℝ Pa) → ℝ) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1nf4LamU Λ) {m : ℝ} (hm : 0 < m)
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → EU 0}
    (hσs : IsScSmooth U σ) {x₀ : S 0} (hx₀ : κf x₀ ∈ Λ)
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0)
    (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1) :
    ∃ B : Set Pa, IsOpen B ∧ κf x₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ W : S 0 → (blocks (p1NAtlas A hA) δ h0 hmono) 0,
        IsOpen {x : S 0 | x ∈ U ∧ κf x ∈ B} ∧
        IsScSmooth {x : S 0 | x ∈ U ∧ κf x ∈ B} W ∧
        ∀ x : S 0, x ∈ U → κf x ∈ B → ρ (p1nf4Enc (κf x)) = 1 →
          (∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
            ((gf (retr (p1nf4Kq hA δ h0 hmono hD cf (κf x, σ x) y)) : S2) : E3)) →
          ∀ (η' : Section E2 twoSpheres) (Dm : S22 → S22),
            (∀ y, η' y = p1NLocInv (p1NFold y) (gf (p1NLoc.ex ⟨p1NFold (Dm y),
              p1NEta hA δ h0 hmono hD (σ x) (Dm y)⟩))) →
            (∀ y, χ y ≠ 0 → Dm (Sum.inl y) = Sum.inl (p1nf4Mu cf (κf x) y) ∧
              p1nsHt (p1nf4Mu cf (κf x) y) ≤ p1nnH1) →
            IsRep (A := p1NAtlas A hA) (p1nseF0 (fun y => χ y • η' (Sum.inl y))) (W x) := by
  obtain ⟨B, hBo, hB₀, hBΛ, W, hVo, hVs, hW⟩ := p1nf4_main_moved_on hA δ h0 hmono hD hG h1 δs
    h0s hmonos hΛ hcf GB hg hρ hρs hm hUo hκc hκs hσs hx₀ χ hχ hχ1
  refine ⟨B, hBo, hB₀, hBΛ, W, hVo, hVs, fun x hx hxB hρ1 hmar η' Dm hT hχμ => ?_⟩
  have e := p1nf4_main_eq_new hA δ h0 hmono hD (cf := cf) (gf := gf)
    ((κf x, σ x) : ((ScBanach.const Pa).prod EU) 0) hT χ hχμ
  rw [← e]
  exact hW x hx hxB hρ1 hmar

end On

/-! ## Witness -/

/-- **Witness**: the second component `σ = snd` of `ℂ ⊕ E` is continuous and sc-smooth on every
open set. -/
theorem p1nf4_snd_witness {E : ScBanach} {U : Set (((ScBanach.const ℂ).prod E) 0)}
    (hUo : IsOpen U) :
    ContinuousOn (fun s : ((ScBanach.const ℂ).prod E) 0 => s.2) U ∧
      IsScSmooth (F := E) U (fun s : ((ScBanach.const ℂ).prod E) 0 => s.2) := by
  have hU : IsScDomain ((ScBanach.const ℂ).prod E) U := p1nsi_isScDomain hUo
  exact ⟨continuous_snd.continuousOn, IsScSmooth.snd hU (isScSmooth_id hU)⟩

end GWMemoir
