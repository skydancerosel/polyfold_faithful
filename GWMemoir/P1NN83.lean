import GWMemoir.P1NN82
import GWMemoir.P1NN17

/-!
# Two ghost-bubble charts of one stratum: the main sphere moved by a smooth family of Möbius maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type) and Theorem 2.55 (p. 56), for the ghost-bubble
charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over `a = 0` the domain map of the transition on the main sphere is `μ_q`, the Möbius map with
`e₀ ↦ e₀`, `e₁ ↦ q`, `e₂ ↦ e₂` (`GWMemoir.P1NN17`).  Over `a ≠ 0` it is the Möbius map
`Ψ_{a′}⁻¹ ∘ μ_P ∘ Ψ_b` of the main regions, which fixes the node but moves `e₀`.  Every Möbius
map is `M_p = p1Mob p` for the triple `p = (M e₀, M e₁, M e₂)`, so this file repeats
`GWMemoir.P1NN17` for a family `κ ↦ M_{p(κ)}` with `p : Pa → Conf₃` smooth on an open `Λ`,
`Pa` a finite-dimensional parameter space:

* `p1nf4Mu`, `p1nf4Mu_apply`: `M_{p(κ)}` as a diffeomorphism of `S²`; **`contMDiffAt_p1nf4Mu`**:
  `(κ, y) ↦ M_{p(κ)}(y)` is `C^∞` at the points of `Λ × S²`;
* **`p1nf4_exists_muFam`**: near every `κ₀ ∈ Λ` an sc-family on the blocks of a constant atlas of
  `sphere3` mapping the representatives of `η` to those of `η ∘ M_{p(κ)}`
  (`GWMemoir.p1nf4_exists_blockFam`);
* `p1nf4_exists_muAFam`: the section `φ η(inl ·) + (1 − φ) η(inl e₂)` of the first sphere moved
  by `M_{p(κ)}`, from the blocks of an atlas of `twoSpheres`;
* `p1nf4Aq`, **`p1nf4_exists_muInputs`**: on `E_{u₀}`, the cut-off section
  `A_{(κ, x)} = ψ ι η_x ∘ M_{p(κ)}` of the first sphere as an sc-smooth map of `(κ, x)`, `κ ∈ B`;
* **`p1nf4_muInputs_moved`**: along an sc-smooth parameter map `x ↦ κ(x)`, an sc-smooth map of
  `x` on `{x ∈ U, κ(x) ∈ B}` whose values represent `ψ ι η_x ∘ M_{p(κ(x))}`;
* `p1nf4_muInputs_witness`: the hypotheses hold for the constant family `p = p1Std`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam isScFam_const famDom famMap isScDomain_famDom)

noncomputable section

namespace GWMemoir

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

/-! ## 1. The Möbius maps of a smooth family of triples -/

section Mu

/-- **`M_{p(κ)}`** as a diffeomorphism of `S²`. -/
def p1nf4Mu (cf : Pa → p1Conf3) (κ : Pa) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  p1MAutDiffeo (p1MobAut (cf κ))

lemma p1nf4Mu_apply (cf : Pa → p1Conf3) (κ : Pa) (y : S2) : p1nf4Mu cf κ y = p1Mob (cf κ) y :=
  rfl

variable {Λ : Set Pa} {cf : Pa → p1Conf3} (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)

include hcf in
/-- **`(κ, y) ↦ M_{p(κ)}(y)` is jointly `C^∞`** at the points of `Λ × S²`. -/
theorem contMDiffAt_p1nf4Mu {κ : Pa} (hκ : κ ∈ Λ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => p1Mob (cf q.1) q.2) (κ, y) := by
  have hp : ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : Pa × S2 => ((cf q.1, q.2) : p1Conf3 × S2)) (κ, y) :=
    ((hcf κ hκ).comp (κ, y) contMDiffAt_fst).prodMk contMDiffAt_snd
  have h : ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        (fun q : Pa × S2 => ((cf q.1, q.2) : p1Conf3 × S2))) (κ, y) :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) (κ, y) (contMDiff_p1Mob _) hp
  exact h

end Mu

/-! ## 2. The families on the blocks -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {Λ : Set Pa} (hΛ : IsOpen Λ) {cf : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)

include hΛ hcf in
/-- **The family `η ↦ η ∘ M_{p(κ)}`** on the blocks of a constant atlas of `sphere3`, near every
`κ₀ ∈ Λ`. -/
theorem p1nf4_exists_muFam (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
    (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set Pa, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ U : Pa → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n Pa (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ κ ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1nf4Mu cf κ y)) (U κ 0 v) :=
  p1nf4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) hΛ
    (Nf := fun q : Pa × S2 => p1Mob (cf q.1) q.2) (N := p1nf4Mu cf)
    (fun _ hκ y => contMDiffAt_p1nf4Mu hcf hκ y) (fun _ _ _ => rfl) As δs h0s hmonos hκ₀

variable (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {c0 : E} (A : SectionAtlas (E := E) twoSpheres (fun _ => c0)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

include hΛ hcf in
/-- **The section of the first sphere moved by `M_{p(κ)}`**: for `φ` smooth on `S²` and vanishing
near `e₂`, near every `κ₀ ∈ Λ`, a family `A(κ)` from the blocks of an atlas of `twoSpheres`
(standard necks, glueing charts) to the blocks of an atlas of `sphere3`, in the class `IsScFam n`
for every `n`, mapping the representatives of `η` to those of
`y ↦ φ(M y) η(inl(M y)) + (1 − φ(M y)) η(inl e₂)`, `M = M_{p(κ)}`. -/
theorem p1nf4_exists_muAFam (hA : IsStdNeck A) (hG : GlueCharts A)
    (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) {κ₀ : Pa}
    (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set Pa, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ Ac : Pa → ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n Pa (blocks A δ h0 hmono) (blocks As δs h0s hmonos) B Ac) ∧
        ∀ κ ∈ B, ∀ (v : (blocks A δ h0 hmono) 0) (η : Section E twoSpheres), IsRep η v →
          IsRep (A := As) (fun y => φ (p1nf4Mu cf κ y) • η (Sum.inl (p1nf4Mu cf κ y)) +
            (1 - φ (p1nf4Mu cf κ y)) • η (Sum.inl (pt 2))) (Ac κ 0 v) := by
  obtain ⟨H, hH⟩ := t4kk_transOut_side As δs h0s hmonos A δ h0 hmono hA hG true φ hφ
  obtain ⟨B, hBo, hκ₀B, hBΛ, U, hU, hUr⟩ := p1nf4_exists_muFam hΛ hcf As δs h0s hmonos hκ₀
  refine ⟨B, hBo, hκ₀B, hBΛ, fun κ => (U κ).comp H, fun n => ?_, fun κ hκ v η hr => ?_⟩
  · exact IsScFam.comp hBo (hU n) (isScFam_const n B H)
  · have h1 := hUr κ hκ _ _ (hH η v hr)
    have e : (fun y => φ (p1nf4Mu cf κ y) • η (t4kkι true (p1nf4Mu cf κ y)) +
        (1 - φ (p1nf4Mu cf κ y)) • η (t4kkι true (pt 2))) = fun y =>
          φ (p1nf4Mu cf κ y) • η (Sum.inl (p1nf4Mu cf κ y)) +
            (1 - φ (p1nf4Mu cf κ y)) • η (Sum.inl (pt 2)) := rfl
    exact p1ns_isRep_congr e h1

end Fam

/-! ## 3. The moved section of the first sphere on `E_{u₀}` -/

section Inputs

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {Λ : Set Pa} (hΛ : IsOpen Λ) {cf : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

variable (cf) in
/-- **The section `A = ψ ι η_x ∘ M_{p(κ)}`** of the first sphere at `(κ, x)`. -/
def p1nf4Aq (q : ((ScBanach.const Pa).prod EU) 0) (y : S2) : E3 :=
  p1nsAf (p1NEta hA δ h0 hmono hD q.2) (p1nf4Mu cf q.1 y)

include hG h1 hΛ hcf in
/-- **The moved section of the first sphere as an sc-smooth map**: near every `κ₀ ∈ Λ`, an open
`B ∋ κ₀` and a map `X` into the blocks of the constant atlas of `sphere3` with values in `ℝ³`,
sc-smooth on `{(κ, x) : κ ∈ B}`, with `X(κ, x)` representing `ψ ι η_x ∘ M_{p(κ)}`. -/
theorem p1nf4_exists_muInputs {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set Pa, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ X : ((ScBanach.const Pa).prod EU) 0 → (blocks (p1nsCst E3 As) δs h0s hmonos) 0,
        IsScSmooth (famDom EU B) X ∧
        ∀ q : ((ScBanach.const Pa).prod EU) 0, q.1 ∈ B →
          IsRep (A := p1nsCst E3 As) (p1nf4Aq hA δ h0 hmono hD cf q) (X q) := by
  obtain ⟨B, hBo, hκ₀B, hBΛ, Ac, hAc, hAcr⟩ := p1nf4_exists_muAFam hΛ hcf (p1nsCst E3 As) δs
    h0s hmonos (p1nsCst E3 A) δ h0 hmono (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG) p1nsPhi
    p1nsPhi_near hκ₀
  set iEU := (p1n_isScSubspace_Eu hA δ h0 hmono hD).inclOp
  have hψ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nsPsi := (p1nsCutS' (4 / 5) (9 / 10)).contMDiff
  set M1 := p1nsMul1 hA δ h0 hmono hψ
  set F₁ : Pa → ScOperator EU (blocks (p1nsCst E3 As) δs h0s hmonos) :=
    fun κ => (ScOperator.id _).comp ((Ac κ).comp (M1.comp iEU))
  have hs1 : IsScSmooth (famDom EU B) (famMap F₁) := fun n =>
    ((hAc n).sandwich (ScOperator.id _) (M1.comp iEU)).isSck hBo
  refine ⟨B, hBo, hκ₀B, hBΛ, famMap F₁, hs1, fun q hq => ?_⟩
  have hv := (p1NEta_spec hA δ h0 hmono hD q.2).2.2.1
  have h1r := p1ns_mul1_isRep hA δ h0 hmono hψ h1 p1nsPsi_node hv
  exact p1ns_isRep_congr (p1ns_aFam_eq (fun y => p1nf4Mu cf q.1 y) _) (hAcr q.1 hq _ _ h1r)

/-! ## 4. Along an sc-smooth parameter map -/

include hG h1 hΛ hcf in
/-- **The moved section of the first sphere along an sc-smooth parameter map**: for `κf : E_{u₀} →
Pa` continuous and sc-smooth on an open `U` and `x₀ ∈ U` with `κf x₀ ∈ Λ`, there is an open
`B ∋ κf x₀` such that `x ↦ X(κf x, x)` is sc-smooth on the open set `{x ∈ U, κf x ∈ B}` and its
values represent `ψ ι η_x ∘ M_{p(κf x)}`. -/
theorem p1nf4_muInputs_moved {U : Set (EU 0)} (hUo : IsOpen U) {κf : EU 0 → Pa}
    (hκc : ContinuousOn κf U) (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {x₀ : EU 0}
    (hx₀ : κf x₀ ∈ Λ) :
    ∃ B : Set Pa, IsOpen B ∧ κf x₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ Y : EU 0 → (blocks (p1nsCst E3 As) δs h0s hmonos) 0,
        IsOpen {x : EU 0 | x ∈ U ∧ κf x ∈ B} ∧
        IsScSmooth {x : EU 0 | x ∈ U ∧ κf x ∈ B} Y ∧
        ∀ x : EU 0, x ∈ U → κf x ∈ B →
          IsRep (A := p1nsCst E3 As)
            (fun y => p1nsAf (p1NEta hA δ h0 hmono hD x) (p1nf4Mu cf (κf x) y)) (Y x) := by
  obtain ⟨B, hBo, hB₀, hBΛ, X, hXs, hXr⟩ := p1nf4_exists_muInputs hA δ h0 hmono hD hG h1 As δs
    h0s hmonos hΛ hcf hx₀
  set V : Set (EU 0) := {x | x ∈ U ∧ κf x ∈ B} with hVdef
  have hVo : IsOpen V := hκc.isOpen_inter_preimage hUo hBo
  have hVd : IsScDomain EU V := p1nsi_isScDomain hVo
  have hk : IsScSmooth (F := ScBanach.const Pa) V κf :=
    IsScSmooth.of_subset hVd (fun x hx => hx.1) hκs
  set ι : EU 0 → ((ScBanach.const Pa).prod EU) 0 := scPair κf id with hιdef
  have hι : IsScSmooth V ι := IsScSmooth.scPair hVd hk (isScSmooth_id hVd)
  refine ⟨B, hBo, hB₀, hBΛ, X ∘ ι, hVo, ?_, fun x hx hxB => ?_⟩
  · exact IsScSmooth.comp hVd (isScDomain_famDom hBo) hXs hι fun x hx => hx.2
  · exact hXr (ι x) hxB

end Inputs

/-! ## 5. Witness -/

/-- **Witness**: the constant family `p = p1Std` on `Λ = univ ⊆ ℂ × ℝ²` satisfies the
smoothness hypothesis, and `M_{p(κ)} = id`; so with the parameter map `κf = 0` on `U = univ`,
the hypotheses of `p1nf4_muInputs_moved` hold at every `x₀`. -/
theorem p1nf4_muInputs_witness :
    IsOpen (univ : Set (ℂ × E2)) ∧
      (∀ κ ∈ (univ : Set (ℂ × E2)),
        ContMDiffAt 𝓘(ℝ, ℂ × E2) p1I3 ∞ (fun _ : ℂ × E2 => p1Std) κ) ∧
      ∀ κ y, p1nf4Mu (fun _ : ℂ × E2 => p1Std) κ y = y :=
  ⟨isOpen_univ, fun _ _ => contMDiffAt_const, fun _ y => by
    rw [p1nf4Mu_apply]; exact p1Mob_std y⟩

end GWMemoir
