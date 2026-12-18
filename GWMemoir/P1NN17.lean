import GWMemoir.P1NN16
import GWMemoir.P1NSmTo9

/-!
# Two ghost-bubble charts of one stratum: the main sphere moved by the domain map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type) and Theorem 2.55 (p. 56), for the ghost-bubble
charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over `a = 0` the transition reads `η` at `D_q y`, `D_q = μ_q ⊔ id`, with the moved point
`q = Q(x) = ψ_z⁻¹(κ₀ + G x)` (`GWMemoir.p1nn_q0_fun`).  Away from the node, on the main sphere,
the section `η` is moved by the Möbius map `μ_q`.  Here `q` runs through a smooth family
`q = Q_f(κ)`, `κ ∈ ℂ`, and:

* `p1nnConfT`, `p1nnMuQ`: the triple `(e₀, q, e₂)` and `μ_q` for all `q` (the standard triple
  where `q ∈ {e₀, e₂}`), `C^∞` in `(κ, y)` on `{κ | Q_f(κ) ≠ e₀, e₂}` (`contMDiffAt_p1nnConfQ`,
  `contMDiffAt_p1nnMuQ`), equal to `μ_q` there (`p1nnMuQ_eq`);
* **`p1nn_exists_muFam`**: near every `κ₀` an sc-family on the blocks of a constant atlas of
  `sphere3` mapping the representatives of `η` to those of `η ∘ μ_{Q_f(κ)}` (Theorem 2.55,
  `GWMemoir.t4r4_exists_blockFam`);
* `p1nn_exists_muAFam`: the section `φ η(inl ·) + (1 − φ) η(inl e₂)` of the first sphere
  (`φ` vanishing near `e₂`), moved by `μ_{Q_f(κ)}`, as such a family from the blocks of an atlas of
  `twoSpheres`;
* **`p1nn_exists_muInputs`**: on `E_{u₀}`, the cut-off section `A_{(κ, x)} = ψ ι η_x ∘ μ_{Q_f(κ)}`
  of the first sphere (`ψ = 1` at height `≤ 4/5`, `0` at height `≥ 9/10`) as an sc-smooth map of
  `(κ, x)`, `κ ∈ B`;
* **`p1nn_muInputs_moved`**: with the moved point of the transition, `κ = ι⁻¹(κ₀ + G x)`, an
  sc-smooth map of `x` on `{‖x‖ < r, κ(x) ∈ B}` whose values represent
  `ψ ι η_x ∘ μ_{ψ_z⁻¹(κ₀ + G x)}`;
* `p1nn_muInputs_witness`: the hypotheses hold for the chart at `e₁` and `κ₀` its chart point.

This is the domain part of the transition on the main sphere away from the node, in the form
used for the chart map to the smooth chart (`GWMemoir.P1NSmTo9`, with `Θ_a` replaced by `μ_q`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam isScFam_const famDom famMap isScDomain_famDom)

noncomputable section

namespace GWMemoir

/-! ## 1. The Möbius maps `μ_q` along a smooth family of points -/

section MuQ

/-- The parameters `κ` whose point `Q_f(κ)` is neither `e₀` nor `e₂`. -/
def p1nnLamQ (Qf : ℂ → S2) : Set ℂ := {κ | Qf κ ≠ pt 0 ∧ Qf κ ≠ pt 2}

lemma isOpen_p1nnLamQ {Qf : ℂ → S2} (hQ : Continuous Qf) : IsOpen (p1nnLamQ Qf) :=
  (isOpen_ne_fun hQ continuous_const).inter (isOpen_ne_fun hQ continuous_const)

open Classical in
/-- **The triple `(e₀, q, e₂)`** for `q ≠ e₀, e₂`, the standard triple otherwise. -/
def p1nnConfT (q : S2) : p1Conf3 :=
  if h : q ≠ pt 0 ∧ q ≠ pt 2 then p1nnConf q h.1 h.2 else p1Std

lemma p1nnConfT_eq {q : S2} (h0 : q ≠ pt 0) (h2 : q ≠ pt 2) :
    p1nnConfT q = p1nnConf q h0 h2 := by
  rw [p1nnConfT, dif_pos ⟨h0, h2⟩]

lemma p1nnConfT_val {q : S2} (h0 : q ≠ pt 0) (h2 : q ≠ pt 2) :
    ((p1nnConfT q : p1Conf3) : S2 × S2 × S2) = (pt 0, q, pt 2) := by
  rw [p1nnConfT_eq h0 h2]
  rfl

variable {Qf : ℂ → S2} (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf)

include hQ in
/-- **`κ ↦ (e₀, Q_f(κ), e₂)` is `C^∞`** into `Conf₃` where `Q_f(κ) ≠ e₀, e₂`. -/
theorem contMDiffAt_p1nnConfQ {κ : ℂ} (hκ : κ ∈ p1nnLamQ Qf) :
    ContMDiffAt 𝓘(ℝ, ℂ) p1I3 ∞ (fun κ => p1nnConfT (Qf κ)) κ := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hv : ContMDiffAt 𝓘(ℝ, ℂ) p1I3 ∞ (fun κ => ((pt 0 : S2), Qf κ, (pt 2 : S2))) κ :=
    contMDiffAt_const.prodMk (hQ.contMDiffAt.prodMk contMDiffAt_const)
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_p1nnLamQ hQ.continuous).mem_nhds hκ] with κ' hκ'
  exact p1nnConfT_val hκ'.1 hκ'.2

include hQ in
/-- **`(κ, y) ↦ μ_{Q_f(κ)}(y)` is jointly `C^∞`** where `Q_f(κ) ≠ e₀, e₂`. -/
theorem contMDiffAt_p1nnMuQ {κ : ℂ} (hκ : κ ∈ p1nnLamQ Qf) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × S2 => p1Mob (p1nnConfT (Qf q.1)) q.2) (κ, y) := by
  have hp : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : ℂ × S2 => ((p1nnConfT (Qf q.1), q.2) : p1Conf3 × S2)) (κ, y) :=
    ((contMDiffAt_p1nnConfQ hQ hκ).comp (κ, y) contMDiffAt_fst).prodMk contMDiffAt_snd
  have h : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        (fun q : ℂ × S2 => ((p1nnConfT (Qf q.1), q.2) : p1Conf3 × S2))) (κ, y) :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) (κ, y) (contMDiff_p1Mob _) hp
  exact h

variable (Qf) in
/-- **`μ_{Q_f(κ)}`** as a diffeomorphism of `S²`. -/
def p1nnMuQ (κ : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  p1MAutDiffeo (p1MobAut (p1nnConfT (Qf κ)))

lemma p1nnMuQ_apply (κ : ℂ) (y : S2) : p1nnMuQ Qf κ y = p1Mob (p1nnConfT (Qf κ)) y := rfl

/-- `p1nnMuQ` is `μ_q` where `q = Q_f(κ) ≠ e₀, e₂`. -/
lemma p1nnMuQ_eq {κ : ℂ} (h0 : Qf κ ≠ pt 0) (h2 : Qf κ ≠ pt 2) (y : S2) :
    p1nnMuQ Qf κ y = p1nnMu (Qf κ) h0 h2 y := by
  rw [p1nnMuQ_apply, p1nnConfT_eq h0 h2]
  rfl

end MuQ

/-! ## 2. The families on the blocks -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {Qf : ℂ → S2} (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf)

include hQ in
/-- **The family `η ↦ η ∘ μ_{Q_f(κ)}`** on the blocks of a constant atlas of `sphere3`, near
every `κ₀` with `Q_f(κ₀) ≠ e₀, e₂`. -/
theorem p1nn_exists_muFam (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
    (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {κ₀ : ℂ} (hκ₀ : κ₀ ∈ p1nnLamQ Qf) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ p1nnLamQ Qf ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ κ ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1nnMuQ Qf κ y)) (U κ 0 v) :=
  t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl)
    (isOpen_p1nnLamQ hQ.continuous)
    (Nf := fun q : ℂ × S2 => p1Mob (p1nnConfT (Qf q.1)) q.2) (N := p1nnMuQ Qf)
    (fun _ hκ y => contMDiffAt_p1nnMuQ hQ hκ y) (fun _ _ _ => rfl) As δs h0s hmonos hκ₀

variable (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {c0 : E} (A : SectionAtlas (E := E) twoSpheres (fun _ => c0)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

include hQ in
/-- **The section of the first sphere moved by `μ_{Q_f(κ)}`**: for `φ` smooth on `S²` and
vanishing near `e₂`, near every `κ₀` with `Q_f(κ₀) ≠ e₀, e₂`, a family `A(κ)` from the blocks of
an atlas of `twoSpheres` (standard necks, glueing charts) to the blocks of an atlas of `sphere3`,
in the class `IsScFam n` for every `n`, mapping the representatives of `η` to those of
`y ↦ φ(μ y) η(inl(μ y)) + (1 − φ(μ y)) η(inl e₂)`, `μ = μ_{Q_f(κ)}`. -/
theorem p1nn_exists_muAFam (hA : IsStdNeck A) (hG : GlueCharts A)
    (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) {κ₀ : ℂ}
    (hκ₀ : κ₀ ∈ p1nnLamQ Qf) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ p1nnLamQ Qf ∧
      ∃ Ac : ℂ → ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks A δ h0 hmono) (blocks As δs h0s hmonos) B Ac) ∧
        ∀ κ ∈ B, ∀ (v : (blocks A δ h0 hmono) 0) (η : Section E twoSpheres), IsRep η v →
          IsRep (A := As) (fun y => φ (p1nnMuQ Qf κ y) • η (Sum.inl (p1nnMuQ Qf κ y)) +
            (1 - φ (p1nnMuQ Qf κ y)) • η (Sum.inl (pt 2))) (Ac κ 0 v) := by
  obtain ⟨H, hH⟩ := t4kk_transOut_side As δs h0s hmonos A δ h0 hmono hA hG true φ hφ
  obtain ⟨B, hBo, hκ₀B, hBΛ, U, hU, hUr⟩ := p1nn_exists_muFam hQ As δs h0s hmonos hκ₀
  refine ⟨B, hBo, hκ₀B, hBΛ, fun κ => (U κ).comp H, fun n => ?_, fun κ hκ v η hr => ?_⟩
  · exact IsScFam.comp hBo (hU n) (isScFam_const n B H)
  · have h1 := hUr κ hκ _ _ (hH η v hr)
    have e : (fun y => φ (p1nnMuQ Qf κ y) • η (t4kkι true (p1nnMuQ Qf κ y)) +
        (1 - φ (p1nnMuQ Qf κ y)) • η (t4kkι true (pt 2))) = fun y =>
          φ (p1nnMuQ Qf κ y) • η (Sum.inl (p1nnMuQ Qf κ y)) +
            (1 - φ (p1nnMuQ Qf κ y)) • η (Sum.inl (pt 2)) := rfl
    exact p1ns_isRep_congr e h1

end Fam

/-! ## 3. The moved section of the first sphere on `E_{u₀}` -/

section Inputs

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {Qf : ℂ → S2} (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

variable (Qf) in
/-- **The section `A = ψ ι η_x ∘ μ_{Q_f(κ)}`** of the first sphere at `(κ, x)`. -/
def p1nnAq (q : ((ScBanach.const ℂ).prod EU) 0) (y : S2) : E3 :=
  p1nsAf (p1NEta hA δ h0 hmono hD q.2) (p1nnMuQ Qf q.1 y)

include hG h1 hQ in
/-- **The moved section of the first sphere as an sc-smooth map**: near every `κ₀` with
`Q_f(κ₀) ≠ e₀, e₂`, an open `B ∋ κ₀` and a map `X` into the blocks of the constant atlas of
`sphere3` with values in `ℝ³`, sc-smooth on `{(κ, x) : κ ∈ B}`, with `X(κ, x)` representing
`ψ ι η_x ∘ μ_{Q_f(κ)}`. -/
theorem p1nn_exists_muInputs {κ₀ : ℂ} (hκ₀ : κ₀ ∈ p1nnLamQ Qf) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ p1nnLamQ Qf ∧
      ∃ X : ((ScBanach.const ℂ).prod EU) 0 → (blocks (p1nsCst E3 As) δs h0s hmonos) 0,
        IsScSmooth (famDom EU B) X ∧
        ∀ q : ((ScBanach.const ℂ).prod EU) 0, q.1 ∈ B →
          IsRep (A := p1nsCst E3 As) (p1nnAq hA δ h0 hmono hD Qf q) (X q) := by
  obtain ⟨B, hBo, hκ₀B, hBΛ, Ac, hAc, hAcr⟩ := p1nn_exists_muAFam hQ (p1nsCst E3 As) δs h0s
    hmonos (p1nsCst E3 A) δ h0 hmono (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG) p1nsPhi
    p1nsPhi_near hκ₀
  set iEU := (p1n_isScSubspace_Eu hA δ h0 hmono hD).inclOp
  have hψ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nsPsi := (p1nsCutS' (4 / 5) (9 / 10)).contMDiff
  set M1 := p1nsMul1 hA δ h0 hmono hψ
  set F₁ : ℂ → ScOperator EU (blocks (p1nsCst E3 As) δs h0s hmonos) :=
    fun κ => (ScOperator.id _).comp ((Ac κ).comp (M1.comp iEU))
  have hs1 : IsScSmooth (famDom EU B) (famMap F₁) := fun n =>
    ((hAc n).sandwich (ScOperator.id _) (M1.comp iEU)).isSck hBo
  refine ⟨B, hBo, hκ₀B, hBΛ, famMap F₁, hs1, fun q hq => ?_⟩
  have hv := (p1NEta_spec hA δ h0 hmono hD q.2).2.2.1
  have h1r := p1ns_mul1_isRep hA δ h0 hmono hψ h1 p1nsPsi_node hv
  exact p1ns_isRep_congr (p1ns_aFam_eq (fun y => p1nnMuQ Qf q.1 y) _) (hAcr q.1 hq _ _ h1r)

/-! ## 4. With the moved point of the transition -/

/-- The chart family of points `κ ↦ ψ_z⁻¹(ι κ)`, `ι : ℂ ≅ ℝ²`. -/
def p1nnQc (z : S2) (κ : ℂ) : S2 := (extChartAt 𝓘(ℝ, E2) z).symm (t4zlR κ)

lemma contMDiff_p1nnQc (z : S2) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (p1nnQc z) :=
  (contMDiff_s2_symm z).comp (t4zlR : ℂ →L[ℝ] E2).contDiff.contMDiff

lemma p1nnQc_symm (z : S2) (w : E2) :
    p1nnQc z (t4zlR.symm w) = (extChartAt 𝓘(ℝ, E2) z).symm w := by
  rw [p1nnQc, ContinuousLinearEquiv.apply_symm_apply]

include hG h1 in
/-- **The moved section of the first sphere along the moved point of the transition**: for `G`
continuous and sc-smooth on `{‖x‖ < r}` and a chart point `κ₀ + G x₀` whose point is not
`e₀, e₂`, there is an open `B` around `ι⁻¹(κ₀ + G x₀)` such that `x ↦ X(ι⁻¹(κ₀ + G x), x)` is
sc-smooth on the open set `{‖x‖ < r, ι⁻¹(κ₀ + G x) ∈ B}` and its values represent
`ψ ι η_x ∘ μ_q`, `q = ψ_z⁻¹(κ₀ + G x)`. -/
theorem p1nn_muInputs_moved (z : S2) (κ₀ : E2) {r : ℝ}
    {G : EU 0 → E2} (hGc : ContinuousOn G {x | ‖x‖ < r})
    (hGs : IsScSmooth (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r} G) {x₀ : EU 0}
    (hx₀ : t4zlR.symm (κ₀ + G x₀) ∈ p1nnLamQ (p1nnQc z)) :
    ∃ B : Set ℂ, IsOpen B ∧ t4zlR.symm (κ₀ + G x₀) ∈ B ∧
      ∃ Y : EU 0 → (blocks (p1nsCst E3 As) δs h0s hmonos) 0,
        IsOpen {x : EU 0 | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B} ∧
        IsScSmooth {x : EU 0 | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B} Y ∧
        ∀ x : EU 0, ‖x‖ < r → t4zlR.symm (κ₀ + G x) ∈ B →
          ∃ (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 0)
            (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 2),
            IsRep (A := p1nsCst E3 As) (fun y => p1nsAf (p1NEta hA δ h0 hmono hD x)
              (p1nnMu ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) hq0 hq2 y)) (Y x) := by
  obtain ⟨B, hBo, hB₀, hBΛ, X, hXs, hXr⟩ := p1nn_exists_muInputs hA δ h0 hmono hD hG h1 As δs
    h0s hmonos (contMDiff_p1nnQc z) hx₀
  -- the parameter map
  set kf : (ScBanach.const E2) 0 → (ScBanach.const ℂ) 0 := fun w => t4zlR.symm (κ₀ + w) with hkf
  have hkf_s : IsScSmooth (E := ScBanach.const E2) (F := ScBanach.const ℂ) univ kf :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _)
      ((t4zlR.symm : E2 →L[ℝ] ℂ).contDiff.comp (contDiff_const.add contDiff_id)).contDiffOn
  set U : Set (EU 0) := {x | ‖x‖ < r} with hUdef
  have hUo : IsOpen U := isOpen_lt continuous_norm continuous_const
  set V : Set (EU 0) := {x | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B} with hVdef
  have hkc : ContinuousOn (fun x => t4zlR.symm (κ₀ + G x)) U :=
    (t4zlR.symm : E2 →L[ℝ] ℂ).continuous.comp_continuousOn (continuousOn_const.add hGc)
  have hVo : IsOpen V := hkc.isOpen_inter_preimage hUo hBo
  have hVd : IsScDomain EU V := p1nsi_isScDomain hVo
  have hk : IsScSmooth V (kf ∘ G) :=
    IsScSmooth.comp hVd (isScDomain_univ _) hkf_s
      (IsScSmooth.of_subset hVd (fun x hx => hx.1) hGs) (mapsTo_univ _ _)
  set ι : EU 0 → ((ScBanach.const ℂ).prod EU) 0 := scPair (kf ∘ G) id with hιdef
  have hι : IsScSmooth V ι := IsScSmooth.scPair hVd hk (isScSmooth_id hVd)
  refine ⟨B, hBo, hB₀, X ∘ ι, hVo, ?_, fun x hx hxB => ?_⟩
  · exact IsScSmooth.comp hVd (isScDomain_famDom hBo) hXs hι fun x hx => hx.2
  · have hΛ := hBΛ hxB
    rw [p1nnLamQ, mem_ofPred_eq, p1nnQc_symm] at hΛ
    refine ⟨hΛ.1, hΛ.2, ?_⟩
    have h := hXr (ι x) hxB
    have e : p1nnAq hA δ h0 hmono hD (p1nnQc z) (ι x) = fun y =>
        p1nsAf (p1NEta hA δ h0 hmono hD x)
          (p1nnMu ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) hΛ.1 hΛ.2 y) := by
      funext y
      change p1nsAf (p1NEta hA δ h0 hmono hD x) (p1nnMuQ (p1nnQc z) (kf (G x)) y) = _
      have h0' : p1nnQc z (kf (G x)) ≠ pt 0 := by rw [hkf, p1nnQc_symm]; exact hΛ.1
      have h2' : p1nnQc z (kf (G x)) ≠ pt 2 := by rw [hkf, p1nnQc_symm]; exact hΛ.2
      rw [p1nnMuQ_eq h0' h2']
      congr 2
      simp only [hkf, p1nnQc_symm]
    exact p1ns_isRep_congr e h

end Inputs

/-! ## 4. Witness -/

/-- **Witness**: at the chart point of `e₁` in the chart at `e₁`, the point is `e₁ ≠ e₀, e₂`, so
the hypothesis of `p1nn_exists_muInputs` and `p1nn_muInputs_moved` holds. -/
theorem p1nn_muInputs_witness :
    t4zlR.symm (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1) + 0) ∈ p1nnLamQ (p1nnQc (pt 1)) := by
  rw [add_zero, p1nnLamQ, mem_ofPred_eq, p1nnQc_symm,
    (extChartAt 𝓘(ℝ, E2) (pt 1 : S2)).left_inv (mem_extChartAt_source _)]
  exact ⟨p1nn_pt01.symm, p1nn_pt12⟩

end GWMemoir
