import GWMemoir.P1TSmTo6
import GWMemoir.P1NSmTo16

/-!
# The charts at `D₁₂₃` and the smooth chart: the inputs of the section part as sc-smooth maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`.

On the overlap the section part of the chart map at `z = (λ, a, η)` is a pointwise function
(`p1tsXg`, `GWMemoir.P1TSmTo6`) of `a`, of the point `θ = Θ_T(a, κ)(y)` of the glued sphere
(`κ = κ₀ + λ`), of the triple `p` of values at the three marked points of the ghost, of the
point of `S²`, and of two sections of trivial bundles on `S²`:

  `A_z(y) = ψ(Θ_T y) ι η(Θ_T y)`,   `Z_z(y) = nodeSec_G a ζ (Θ_T y)`,

with `ψ = 1 - cut(4/5, 9/10)`, `ζ = p1nsZeta (cut(-1/2, 0)) η` as for `N_s`
(`GWMemoir.P1NSmTo9`).  This file produces these inputs as one sc-smooth map of `z` with values in
the input space `p1nsX 10` of the composition operator of `GWMemoir.P1NSmTo5`, over an open set
`(a, κ) ∈ B` around any `(a₀, κ₁)` with `0 < |a₀| < 1/2`, `P1TripLam l κ₁`.

The parameter of the families of `GWMemoir.P1TSmTo5` is `(a, κ)`, the parameter of the chart is
`(a, λ)` with `κ = κ₀ + λ`: the families are moved along the translation `(a, λ) ↦ (a, κ₀ + λ)`
(**`p1ts_isScFam_affine`**).  The three values `η(zᵢ(κ))` at the marked points of the ghost
depend on `λ` through the moving point `χ⁻¹(lκ)`: they enter as the sc-smooth map `p1tstMk`
(`GWMemoir.P1TSmTo2`), not as a linear map.

* **`p1ts_isScFam_affine`**: a family in the class `IsScFam n`, pulled back along an affine map
  of the parameters, is in the class `IsScFam n`;
* `p1tsEnc`: a linear identification of `(ℂ × ℂ) × (ℝ²)³` with `ℝ¹⁰`; `p1tsPar`: `z ↦ (a, λ)`;
  `p1tsLam`: `z ↦ (a, λ, η(zᵢ(κ)))` in `ℝ¹⁰`, **`p1tsLam_isScSmooth`**;
* `p1tsEta`, `p1tsAz`, `p1tsZz`: the section `η` of `z` on `twoSpheres` and the sections `A_z`,
  `Z_z`; `p1tsXDom`: the domain `{κ₀ + λ ∈ Λ₀, (a, κ) ∈ B} × U`;
* **`p1ts_exists_inputs`**: an sc-smooth map `X` on `p1tsXDom` with `X(z) = (λ(z), v₁, v₂, 0)`,
  `v₁` representing `A_z` and `v₂` representing `ι Z_z`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Families pulled back along affine maps of the parameters -/

section Affine

/-- **A family in the class `IsScFam n`, pulled back along an affine map** `a ↦ φ a + w` of the
parameters, is in the class `IsScFam n`. -/
theorem p1ts_isScFam_affine : ∀ {n : ℕ} {W W₂ : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] {X Y : ScBanach} {B : Set W}
    {T : W → ScOperator X Y}, IsScFam n W X Y B T → ∀ (φ : W₂ →L[ℝ] W) (w : W) {B₂ : Set W₂},
      MapsTo (fun a => φ a + w) B₂ B → IsScFam n W₂ X Y B₂ (fun a => T (φ a + w))
  | 0, _, _, _, _, _, _, _, _, _, _, h, φ, w, _, hφ => fun m =>
    (h m).comp (((φ.continuous.add continuous_const).comp continuous_fst).prodMk
      continuous_snd).continuousOn fun p hp => ⟨hφ hp.1, mem_univ _⟩
  | n + 1, W, W₂, _, _, _, _, X, Y, B, T, h, φ, w, B₂, hφ => by
    obtain ⟨hC, T', hD, h'⟩ := h
    refine ⟨fun m => (hC m).comp (((φ.continuous.add continuous_const).comp
      continuous_fst).prodMk continuous_snd).continuousOn fun p hp => ⟨hφ hp.1, mem_univ _⟩,
      fun q => T' ((φ.prodMap φ) q + (w, 0)), fun m ξ a ha => ?_,
      p1ts_isScFam_affine h' (φ.prodMap φ) (w, 0) fun q hq => ⟨hφ hq.1, mem_univ _⟩⟩
    obtain ⟨L, hL, hLv⟩ := hD m ξ (φ a + w) (hφ ha)
    have hc := HasFDerivAt.comp a hL (φ.hasFDerivAt.add_const w)
    refine ⟨L.comp φ, hc, fun b => ?_⟩
    have e : (φ.prodMap φ) (a, b) + (w, 0) = (φ a + w, φ b) :=
      Prod.ext rfl (add_zero _)
    rw [ContinuousLinearMap.comp_apply, hLv]
    show T' (φ a + w, φ b) m ξ = T' ((φ.prodMap φ) (a, b) + (w, 0)) m ξ
    rw [e]

end Affine

/-! ## 2. The finite-dimensional parameters -/

section Lam

lemma p1ts_finrank10 :
    Module.finrank ℝ ((ℂ × ℂ) × (E2 × E2 × E2)) = Module.finrank ℝ (Fin 10 → ℝ) := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Complex.finrank_real_complex, Module.finrank_fin_fun]
  simp [finrank_euclideanSpace]

/-- **A linear identification of `(ℂ × ℂ) × (ℝ²)³` with `ℝ¹⁰`.** -/
def p1tsEnc : ((ℂ × ℂ) × (E2 × E2 × E2)) ≃L[ℝ] (Fin 10 → ℝ) :=
  (LinearEquiv.ofFinrankEq _ _ p1ts_finrank10).toContinuousLinearEquiv

variable (C : NTChart sphTree2 ntCentre2)

/-- **The parameters `(a, λ)` of a point `z = (λ, a, η)` of the chart domain.** -/
def p1tsPar : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0 →L[ℝ] ℂ × ℂ :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin sphTree2.k => ℂ) p1nbJ).comp
      (ContinuousLinearMap.snd ℝ ℂ (Fin sphTree2.k → ℂ))).prod
    (ContinuousLinearMap.fst ℝ ℂ (Fin sphTree2.k → ℂ))).comp
    (ContinuousLinearMap.fst ℝ (ℂ × (Fin sphTree2.k → ℂ)) ((ntEuSc C) 0))

lemma p1tsPar_apply (z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :
    p1tsPar C z = (z.1.2 p1nbJ, z.1.1) := rfl

/-- **The parameters `(a, λ, η(zᵢ(κ₀ + λ)))` of `z` in `ℝ¹⁰`**, `zᵢ` the three marked points
of the ghost. -/
def p1tsLam (l κ₀ : ℂ) (z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) : Fin 10 → ℝ :=
  p1tsEnc (p1tsPar C z, p1tstMk C l κ₀ z)

lemma p1tsEnc_symm_lam (l κ₀ : ℂ) (z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :
    p1tsEnc.symm (p1tsLam C l κ₀ z) = ((z.1.2 p1nbJ, z.1.1), p1tstMk C l κ₀ z) :=
  p1tsEnc.symm_apply_apply _

/-- **The parameters are sc-smooth** on the domain `{κ₀ + λ ∈ Λ₀} × U`. -/
theorem p1tsLam_isScSmooth (l : ℂ) {Λ₀ : Set ℂ} (hΛo : IsOpen Λ₀)
    (hΛl : Λ₀ ⊆ {κ | P1TripLam l κ}) (κ₀ : ℂ)
    {U : Set ((parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0)} (hU : IsOpen U) :
    IsScSmooth (E := parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C))
      (F := ScBanach.const (Fin 10 → ℝ)) (p1trcDom Λ₀ κ₀ U) (p1tsLam C l κ₀) := by
  have hD := p1trcDom_isScDomain (V := Fin sphTree2.k → ℂ) (E := ntEuSc C) (κ₀ := κ₀) hU hΛo
  have hp := ((p1cev_clm_isScSmooth (p1tsPar C)).of_subset hD (subset_univ _)).scPair hD
    (p1tst_mk_isScSmooth C l hΛo hΛl κ₀ hU)
  exact (p1cev_clm_isScSmooth (W := (ScBanach.const (ℂ × ℂ)).prod
    (ScBanach.const (E2 × E2 × E2)))
    (p1tsEnc : ((ℂ × ℂ) × (E2 × E2 × E2)) →L[ℝ] (Fin 10 → ℝ))).comp hD (isScDomain_univ _) hp
      (mapsTo_univ _ _)

lemma continuousOn_p1tsLam (l : ℂ) {Λ₀ : Set ℂ} (hΛo : IsOpen Λ₀)
    (hΛl : Λ₀ ⊆ {κ | P1TripLam l κ}) (κ₀ : ℂ)
    {U : Set ((parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0)} (hU : IsOpen U) :
    ContinuousOn (p1tsLam C l κ₀) (p1trcDom Λ₀ κ₀ U) :=
  (p1tsLam_isScSmooth C l hΛo hΛl κ₀ hU 0).continuousOn_base

lemma continuousOn_p1tstMk (l : ℂ) {Λ₀ : Set ℂ} (hΛo : IsOpen Λ₀)
    (hΛl : Λ₀ ⊆ {κ | P1TripLam l κ}) (κ₀ : ℂ)
    {U : Set ((parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0)} (hU : IsOpen U) :
    ContinuousOn (p1tstMk C l κ₀) (p1trcDom Λ₀ κ₀ U) :=
  (p1tst_mk_isScSmooth C l hΛo hΛl κ₀ hU 0).continuousOn_base

end Lam

/-! ## 3. The inputs as one sc-smooth map -/

section Inputs

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

local notation "DT" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

/-- The section `η` on `twoSpheres` of a point `z = (λ, a, η)` of the chart domain. -/
abbrev p1tsEta (z : DT 0) : Section E2 twoSpheres :=
  p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle z.2)

/-- The section `A_z = ψ ι η_z ∘ Θ_T(a, κ₀ + λ)` at `z = (λ, a, η)`. -/
def p1tsAz (l κ₀ : ℂ) (z : DT 0) (y : S2) : E3 :=
  p1nsAf (p1tsEta C hle z) (p1tsTh l (z.1.2 p1nbJ) (κ₀ + z.1.1) y)

/-- The section `Z_z = nodeSec_G a ζ_z ∘ Θ_T(a, κ₀ + λ)`, `ζ_z = p1nsZeta χ̃ η_z`. -/
def p1tsZz (l κ₀ : ℂ) (z : DT 0) (y : S2) : E2 :=
  nodeSec_G stdCutoff (z.1.2 p1nbJ) (p1nsZeta p1nsChit (p1tsEta C hle z))
    (p1tsTh l (z.1.2 p1nbJ) (κ₀ + z.1.1) y)

/-- **The domain of the inputs**: `{κ₀ + λ ∈ Λ₀, (a, κ₀ + λ) ∈ B} × U`. -/
def p1tsXDom (Λ₀ : Set ℂ) (κ₀ : ℂ) (U : Set ((parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0))
    (B : Set (ℂ × ℂ)) : Set (DT 0) :=
  p1trcDom Λ₀ κ₀ U ∩ {z | (z.1.2 p1nbJ, κ₀ + z.1.1) ∈ B}

lemma isOpen_p1tsXDom {Λ₀ : Set ℂ} (hΛo : IsOpen Λ₀) (κ₀ : ℂ)
    {U : Set ((parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0)} (hU : IsOpen U) {B : Set (ℂ × ℂ)}
    (hB : IsOpen B) : IsOpen (p1tsXDom C Λ₀ κ₀ U B) := by
  refine (p1trcDom_isOpen hU hΛo).inter (hB.preimage ?_)
  have h1 : Continuous fun z : DT 0 => z.1.2 p1nbJ :=
    (continuous_apply p1nbJ).comp (continuous_snd.comp continuous_fst)
  have h2 : Continuous fun z : DT 0 => κ₀ + z.1.1 :=
    continuous_const.add (continuous_fst.comp continuous_fst)
  exact h1.prodMk h2

lemma isScDomain_p1tsXDom {Λ₀ : Set ℂ} (hΛo : IsOpen Λ₀) (κ₀ : ℂ)
    {U : Set ((parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0)} (hU : IsOpen U) {B : Set (ℂ × ℂ)}
    (hB : IsOpen B) : IsScDomain DT (p1tsXDom C Λ₀ κ₀ U B) :=
  (relOpen_of_isOpen (isOpen_p1tsXDom C hΛo κ₀ hU hB)).isScDomain

/-- The point `(a, λ)` and the section of a point of the chart domain. -/
def p1tsLz (z : DT 0) : ((ScBanach.const (ℂ × ℂ)).prod (ntEuSc C)) 0 :=
  scPair (p1tsPar C) ((ScBanach.prodSndOp (ScBanach.const (ℂ × (Fin sphTree2.k → ℂ)))
    (ntEuSc C)) 0) z

lemma p1tsLz_isScSmooth :
    IsScSmooth (E := DT) (F := (ScBanach.const (ℂ × ℂ)).prod (ntEuSc C)) univ (p1tsLz C) :=
  (p1cev_clm_isScSmooth (p1tsPar C)).scPair (isScDomain_univ _)
    ((ScBanach.prodSndOp (ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) (ntEuSc C)).isScSmooth
      (isScDomain_univ _))

variable (h1 : ∀ j, (ntA2 C).s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

include h1 in
/-- **The inputs as one sc-smooth map**: for `0 < |a₀| < 1/2` and `P1TripLam l κ₁`, an open
`B ∋ (a₀, κ₁)` in `{0 < |a| < 1/2} × {P1TripLam l}` and a map `X` into `ℝ¹⁰ ⊕ (blocks)³`,
sc-smooth on `p1tsXDom`, with `X(z) = (λ(z), v₁, v₂, 0)`, `v₁` representing `A_z` and `v₂`
representing `ι Z_z`. -/
theorem p1ts_exists_inputs (l : ℂ) {Λ₀ : Set ℂ} (hΛo : IsOpen Λ₀)
    (hΛl : Λ₀ ⊆ {κ | P1TripLam l κ}) (κ₀ : ℂ)
    {U : Set ((parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0)} (hU : IsOpen U) {a₀ κ₁ : ℂ}
    (ha₀ : a₀ ∈ t4kΛ) (hκ₁ : P1TripLam l κ₁) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₀, κ₁) ∈ B ∧ B ⊆ t4kΛ ×ˢ {κ | P1TripLam l κ} ∧
      ∃ X : DT 0 → (p1nsX 10 As δs h0s hmonos) 0,
        IsScSmooth (p1tsXDom C Λ₀ κ₀ U B) X ∧
        ∀ z ∈ p1tsXDom C Λ₀ κ₀ U B,
          ((X z).1 : Fin 10 → ℝ) = p1tsLam C l κ₀ z ∧
          IsRep (A := p1nsCst E3 As) (p1tsAz C hle l κ₀ z) (X z).2.1 ∧
          IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1tsZz C hle l κ₀ z y)) (X z).2.2.1 ∧
          (X z).2.2.2 = 0 := by
  have hA := p1nb_isStdNeck C
  have hG := p1nb_glueCharts C
  obtain ⟨B₁, hB₁o, h₀B₁, hB₁Λ, Ac, hAc, hAcr⟩ := p1ts_exists_aFam (p1nsCst E3 As) δs h0s
    hmonos (p1nsCst E3 (ntA2 C)) C.δ C.h0 C.hmono l (p1nsCst_isStdNeck hA)
    (p1nsCst_glueCharts hG) p1nsPhi p1nsPhi_near ha₀ hκ₁
  obtain ⟨B₂, hB₂o, h₀B₂, -, Zc, hZc, hZcr⟩ := p1ts_exists_zFam (p1nsCst E2 As) δs h0s
    hmonos (p1nsCst E2 (ntA2 C)) C.δ C.h0 C.hmono l (p1nsCst_isStdNeck hA)
    (p1nsCst_glueCharts hG) (le_refl (1 / 2 : ℝ)) ha₀.1 ha₀.2 hκ₁
  set B := B₁ ∩ B₂ with hBdef
  have hBo : IsOpen B := hB₁o.inter hB₂o
  set B' : Set (ℂ × ℂ) := {w | (w.1, κ₀ + w.2) ∈ B} with hB'def
  have hB'o : IsOpen B' :=
    hBo.preimage (continuous_fst.prodMk (continuous_const.add continuous_snd))
  have hmaps : MapsTo (fun w : ℂ × ℂ => ContinuousLinearMap.id ℝ (ℂ × ℂ) w + (0, κ₀)) B' B :=
    fun w hw => by
      have e : ContinuousLinearMap.id ℝ (ℂ × ℂ) w + (0, κ₀) = (w.1, κ₀ + w.2) :=
        Prod.ext (add_zero _) (add_comm _ _)
      show ContinuousLinearMap.id ℝ (ℂ × ℂ) w + (0, κ₀) ∈ B
      rw [e]; exact hw
  have etr : ∀ {Y Z : ScBanach} (G : ℂ × ℂ → ScOperator Y Z),
      (fun w : ℂ × ℂ => G (ContinuousLinearMap.id ℝ (ℂ × ℂ) w + (0, κ₀))) =
        fun w => G (w.1, κ₀ + w.2) := fun G =>
    funext fun w => congrArg G (Prod.ext (add_zero _) (add_comm _ _))
  set iT := (nt_isScSubspace_Eu C).inclOp
  have hψ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nsPsi := (p1nsCutS' (4 / 5) (9 / 10)).contMDiff
  have hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nsChit := contMDiff_p1nsCut _ _
  have hχ0 : ∀ y, p1nsHt y ≤ -1 / 2 → p1nsChit y = 0 := fun y hy => p1nsChit_eq_zero hy
  set M1 := p1nsMul1 hA C.δ C.h0 C.hmono hψ
  set M2 := p1nsMul2 hA C.δ C.h0 C.hmono hχ hχ0
  set F₁ : ℂ × ℂ → ScOperator (ntEuSc C) (blocks (p1nsCst E3 As) δs h0s hmonos) :=
    fun w => (ScOperator.id _).comp ((Ac (w.1, κ₀ + w.2)).comp (M1.comp iT)) with hF₁def
  set F₂ : ℂ × ℂ → ScOperator (ntEuSc C) (blocks (p1nsCst E3 As) δs h0s hmonos) :=
    fun w => (p1nsJ δs h0s hmonos).comp ((Zc (w.1, κ₀ + w.2)).comp (M2.comp iT)) with hF₂def
  have hf₁ : ∀ n, IsScFam n (ℂ × ℂ) (ntEuSc C) (blocks (p1nsCst E3 As) δs h0s hmonos) B' F₁ :=
    fun n => by
      have h := p1ts_isScFam_affine (((hAc n).mono inter_subset_left).sandwich
        (ScOperator.id _) (M1.comp iT)) (ContinuousLinearMap.id ℝ (ℂ × ℂ)) (0, κ₀) hmaps
      rw [etr (fun w => (ScOperator.id _).comp ((Ac w).comp (M1.comp iT)))] at h
      exact h
  have hf₂ : ∀ n, IsScFam n (ℂ × ℂ) (ntEuSc C) (blocks (p1nsCst E3 As) δs h0s hmonos) B' F₂ :=
    fun n => by
      have h := p1ts_isScFam_affine (((hZc n).mono inter_subset_right).sandwich
        (p1nsJ δs h0s hmonos) (M2.comp iT)) (ContinuousLinearMap.id ℝ (ℂ × ℂ)) (0, κ₀) hmaps
      rw [etr (fun w => (p1nsJ δs h0s hmonos).comp ((Zc w).comp (M2.comp iT)))] at h
      exact h
  have hD := isScDomain_p1tsXDom C hΛo κ₀ hU hBo
  have hdB' := isScDomain_famDom (X := ntEuSc C) hB'o
  have hLz := (p1tsLz_isScSmooth C).of_subset hD (subset_univ _)
  have hLzm : MapsTo (p1tsLz C) (p1tsXDom C Λ₀ κ₀ U B) (famDom (ntEuSc C) B') :=
    fun z hz => hz.2
  have hs1 : IsScSmooth (p1tsXDom C Λ₀ κ₀ U B) (famMap F₁ ∘ p1tsLz C) :=
    IsScSmooth.comp hD hdB' (fun n => (hf₁ n).isSck hB'o) hLz hLzm
  have hs2 : IsScSmooth (p1tsXDom C Λ₀ κ₀ U B) (famMap F₂ ∘ p1tsLz C) :=
    IsScSmooth.comp hD hdB' (fun n => (hf₂ n).isSck hB'o) hLz hLzm
  have hs0 := (ScOperator.zeroOp DT (blocks (p1nsCst E3 As) δs h0s hmonos)).isScSmooth hD
  have hsl : IsScSmooth (E := DT) (F := ScBanach.const (Fin 10 → ℝ)) (p1tsXDom C Λ₀ κ₀ U B)
      (p1tsLam C l κ₀) :=
    (p1tsLam_isScSmooth C l hΛo hΛl κ₀ hU).of_subset hD inter_subset_left
  refine ⟨B, hBo, ⟨h₀B₁, h₀B₂⟩, fun w hw => hB₁Λ hw.1,
    scPair (p1tsLam C l κ₀) (scPair (famMap F₁ ∘ p1tsLz C) (scPair (famMap F₂ ∘ p1tsLz C)
      (ScOperator.zeroOp DT (blocks (p1nsCst E3 As) δs h0s hmonos) 0))),
    hsl.scPair hD (hs1.scPair hD (hs2.scPair hD hs0)), fun z hz => ⟨rfl, ?_, ?_, rfl⟩⟩
  · have hv := (p1NEta_spec hA C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle z.2)).2.2.1
    have h1r := p1ns_mul1_isRep hA C.δ C.h0 C.hmono hψ h1 p1nsPsi_node hv
    exact p1ns_isRep_congr (p1ns_aFam_eq (fun y => p1tsTh l (z.1.2 p1nbJ) (κ₀ + z.1.1) y) _)
      (hAcr _ hz.2.1 _ _ h1r)
  · have hsp := p1NEta_spec hA C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle z.2)
    have h1r := p1ns_mul2_isRep hA C.δ C.h0 C.hmono hχ hχ0 h1
      (fun y hy => p1nsChit_eq_one (by linarith)) hsp.2.2.1
    have hzc := p1ns_zeta_continuous hχ.continuous hχ0 hsp.1
    have hzm := p1ns_zeta_matching (χt := p1nsChit)
      (p1nsChit_eq_one (by rw [p1nsHt_pt2]; norm_num)) hsp.2.1
    exact p1nsJ_isRep (hZcr _ hz.2.2 _ _ h1r hzc hzm)

end Inputs

end GWMemoir
