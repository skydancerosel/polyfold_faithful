import GWMemoir.P1NN20

/-!
# Two ghost-bubble charts of one stratum: the main-sphere part as an sc-smooth map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), Proposition 4.12 and Theorem 5.7, for the
ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

With the coefficients of `GWMemoir.P1NN20`, the composition operator of `GWMemoir.P1NSmTo5`
applied to the moved sections `A`, `Z` of `GWMemoir.P1NN17`/`P1NN18` gives the new section of
the transition on the main sphere as an sc-smooth map of the old section `x`:

* `p1nsSB_lacLvl`, **`isScSmooth_p1nsSB`**: the output blocks of the composition operator form
  an sc-smooth map into the blocks of the atlas of `S²` (without the projection onto the section
  space);
* `p1nnEncOp`: `(κ, x) ↦ κ ∈ ℝ²` as an sc-operator;
* **`p1nn_exists_inputs`**: `(κ, x) ↦ (κ, A, ι Z, 0)` as an sc-smooth map into the inputs, near
  every `κ₀` with `Q_f(κ₀) ≠ e₀, e₂`;
* `p1nnKq`: the point `K(μ y, A(y), Z(y))` at `(κ, x)`;
* **`p1nn_out_moved`**: along the moved point `q = ψ_z⁻¹(κ₀ + G x)` of the transition, an
  sc-smooth map `x ↦ Y(x)` into the blocks of the atlas of `S²` whose value represents
  `y ↦ ex_y⁻¹(g(N K))` wherever the bump `ρ` is `1` at the parameter and the margin
  `1 + ⟪c(y), g(N K)⟫ ≥ 2m` holds;
* **`p1nn_out_eq_new`**: where the height of `μ y` is `≤ h₁`, this is the new section `η'(y)` of
  the transition (with its formula `η'(y) = ex_y⁻¹(g(ex_{D y} η(D y)))` and `D y = μ y`);
* `p1nn_out_witness`: the hypotheses of `p1nn_out_moved` hold for `G = 0` at the chart point of
  `e₁` in the chart at `e₁`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam isScFam_const famDom famMap isScDomain_famDom)

noncomputable section

namespace GWMemoir

/-! ## 1. The output blocks as an sc-smooth map -/

section SB

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (GB : GlueData (p1nsCst E3 A))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {d : ℕ} (g : P1nsCoef A d)

/-- **The output blocks have `C^∞` level maps.** -/
theorem p1nsSB_lacLvl : LacLvl (E := p1nsX d A δ h0 hmono) (F := blocks A δ h0 hmono)
    (p1nsSB GB δ h0 hmono g 0) where
  mem m x := ⟨p1nsSB GB δ h0 hmono g m x, toBase_p1nsSB GB δ h0 hmono g m x⟩
  cd m := by
    have e : levelMap (p1nsSB GB δ h0 hmono g 0) m = p1nsSB GB δ h0 hmono g m :=
      funext fun x => levelMap_eq_of_toBase_eq (toBase_p1nsSB GB δ h0 hmono g m x)
    rw [e]
    exact contDiff_p1nsSB GB δ h0 hmono g m

/-- **The output blocks are sc-smooth** on every open set. -/
theorem isScSmooth_p1nsSB {U : Set ((p1nsX d A δ h0 hmono) 0)} (hU : IsOpen U) :
    IsScSmooth U (p1nsSB GB δ h0 hmono g 0) :=
  (p1nsSB_lacLvl GB δ h0 hmono g).isScSmooth hU

end SB

/-! ## 2. The inputs -/

section Inputs

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- The parameter `κ ∈ ℝ²` of `(κ, x)`, as a continuous linear map. -/
def p1nnEncL : ((ScBanach.const ℂ).prod EU) 0 →L[ℝ] (Fin 2 → ℝ) :=
  (p1nnEnc : ℂ →L[ℝ] (Fin 2 → ℝ)).comp (ContinuousLinearMap.fst ℝ ℂ (EU 0))

/-- **The parameter as an sc-operator** into the constant sc-Banach space `ℝ²`. -/
def p1nnEncOp : ScOperator ((ScBanach.const ℂ).prod EU) (ScBanach.const (Fin 2 → ℝ)) :=
  IsScOperator.toScOperator (T₀ := p1nnEncL hA δ h0 hmono hD) fun n =>
    ⟨(p1nnEncL hA δ h0 hmono hD).comp (((ScBanach.const ℂ).prod EU).toBase n), fun x => by
        rw [ScBanach.const_toBase]; rfl⟩

lemma p1nnEncOp_zero : p1nnEncOp hA δ h0 hmono hD 0 = p1nnEncL hA δ h0 hmono hD :=
  IsScOperator.toScOperator_zero _

variable {Qf : ℂ → S2} (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf)

include hG h1 hQ in
/-- **The inputs as one sc-smooth map**: near every `κ₀` with `Q_f(κ₀) ≠ e₀, e₂`, an open
`B ∋ κ₀` and a map `X` into `ℝ² ⊕ (blocks)³`, sc-smooth on `{(κ, x) : κ ∈ B}`, with
`X(κ, x) = (κ, v₁, v₂, 0)`, `v₁` representing `A = ψ ι η_x ∘ μ` and `v₂` representing `ι Z`. -/
theorem p1nn_exists_inputs {κ₀ : ℂ} (hκ₀ : κ₀ ∈ p1nnLamQ Qf) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ p1nnLamQ Qf ∧
      ∃ X : ((ScBanach.const ℂ).prod EU) 0 → (p1nsX 2 As δs h0s hmonos) 0,
        IsScSmooth (famDom EU B) X ∧
        ∀ q : ((ScBanach.const ℂ).prod EU) 0, q.1 ∈ B →
          ((X q).1 : Fin 2 → ℝ) = p1nnEnc q.1 ∧
          IsRep (A := p1nsCst E3 As) (p1nnAq hA δ h0 hmono hD Qf q) (X q).2.1 ∧
          IsRep (A := p1nsCst E3 As)
            (fun y => p1nsI23 (p1nnZq hA δ h0 hmono hD Qf p1nnPhiB q y)) (X q).2.2.1 ∧
          (X q).2.2.2 = 0 := by
  obtain ⟨B₁, hB₁o, hκ₁, hB₁Λ, XA, hXA, hXAr⟩ := p1nn_exists_muInputs hA δ h0 hmono hD hG h1
    As δs h0s hmonos hQ hκ₀
  obtain ⟨B₂, hB₂o, hκ₂, -, XZ, hXZ, hXZr⟩ := p1nn_exists_muZInputs hA δ h0 hmono hD hG h1
    As δs h0s hmonos hQ p1nnPhiB p1nnPhiB_near hκ₀
  have hBo : IsOpen (B₁ ∩ B₂) := hB₁o.inter hB₂o
  have hd := isScDomain_famDom (X := EU) hBo
  have hs1 : IsScSmooth (famDom EU (B₁ ∩ B₂)) XA :=
    IsScSmooth.of_subset hd (fun q hq => hq.1) hXA
  have hs2' : IsScSmooth (famDom EU (B₁ ∩ B₂)) XZ :=
    IsScSmooth.of_subset hd (fun q hq => hq.2) hXZ
  have hs2 : IsScSmooth (famDom EU (B₁ ∩ B₂)) (fun q => p1nsJ δs h0s hmonos 0 (XZ q)) :=
    IsScSmooth.comp hd (isScDomain_univ _)
      ((p1nsJ (As := As) δs h0s hmonos).isScSmooth (isScDomain_univ _)) hs2'
      (mapsTo_univ _ _)
  have hs0 := (ScOperator.zeroOp ((ScBanach.const ℂ).prod EU)
    (blocks (p1nsCst E3 As) δs h0s hmonos)).isScSmooth hd
  have hsl := (p1nnEncOp hA δ h0 hmono hD).isScSmooth hd
  refine ⟨B₁ ∩ B₂, hBo, ⟨hκ₁, hκ₂⟩, fun κ hκ => hB₁Λ hκ.1,
    scPair (p1nnEncOp hA δ h0 hmono hD 0) (scPair XA (scPair
      (fun q => p1nsJ δs h0s hmonos 0 (XZ q))
      (ScOperator.zeroOp ((ScBanach.const ℂ).prod EU) (blocks (p1nsCst E3 As) δs h0s hmonos) 0))),
    hsl.scPair hd (hs1.scPair hd (hs2.scPair hd hs0)), fun q hq => ⟨?_, ?_, ?_, rfl⟩⟩
  · change p1nnEncOp hA δ h0 hmono hD 0 q = _
    rw [p1nnEncOp_zero]
    rfl
  · exact hXAr q hq.1
  · exact p1nsJ_isRep (hXZr q hq.2)

end Inputs

/-! ## 3. The new section on the main sphere along the moved point -/

section Out

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

local notation "EU" => p1NEuSc hA δ h0 hmono hD

variable (Qf : ℂ → S2) in
/-- **The point `K(μ y, A(y), Z(y))`** at `(κ, x)`, `μ = μ_{Q_f(κ)}`. -/
def p1nnKq (q : ((ScBanach.const ℂ).prod EU) 0) (y : S2) : E3 :=
  p1nnKE (p1nnMuQ Qf q.1 y) (p1nnAq hA δ h0 hmono hD Qf q y)
    (p1nnZq hA δ h0 hmono hD Qf p1nnPhiB q y)

include hG h1 in
/-- **The new section on the main sphere as an sc-smooth map of the old section**: for `G`
continuous and sc-smooth on `{‖x‖ < r}`, a chart point `κ₀ + G x₀` whose point is not `e₀, e₂`,
a smooth `g`, a smooth bump `ρ` supported where `Q(κ) ≠ e₀, e₂` and `m > 0`, there are an open
`B ∋ ι⁻¹(κ₀ + G x₀)` and a map `Y`, sc-smooth on the open set
`V = {‖x‖ < r, ι⁻¹(κ₀ + G x) ∈ B}` into the blocks of the atlas of `S²`, such that at every
`x ∈ V` with `ρ = 1` at the parameter and `1 + ⟪c(y), g(N K(y))⟫ ≥ 2m` for all `y`, `Y(x)`
represents `y ↦ ex_y⁻¹(g(N K(y)))`, `K = p1nnKq` at `(ι⁻¹(κ₀ + G x), x)`. -/
theorem p1nn_out_moved (GB : GlueData (p1nsCst E3 As)) (z : S2) {gf : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) {ρ : (Fin 2 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nnLamU (p1nnQc z)) {m : ℝ} (hm : 0 < m) (κ₀ : E2) {r : ℝ}
    {G : EU 0 → E2} (hGc : ContinuousOn G {x | ‖x‖ < r})
    (hGs : IsScSmooth (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r} G) {x₀ : EU 0}
    (hx₀ : t4zlR.symm (κ₀ + G x₀) ∈ p1nnLamQ (p1nnQc z)) :
    ∃ B : Set ℂ, IsOpen B ∧ t4zlR.symm (κ₀ + G x₀) ∈ B ∧
      ∃ Y : EU 0 → (blocks As δs h0s hmonos) 0,
        IsOpen {x : EU 0 | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B} ∧
        IsScSmooth {x : EU 0 | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B} Y ∧
        ∀ x : EU 0, ‖x‖ < r → t4zlR.symm (κ₀ + G x) ∈ B →
          ρ (p1nnEnc (t4zlR.symm (κ₀ + G x))) = 1 →
          (∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
            ((gf (retr (p1nnKq hA δ h0 hmono hD (p1nnQc z)
              ((t4zlR.symm (κ₀ + G x) : ℂ), x) y)) : S2) : E3)) →
          IsRep (fun y : sphere3.S => p1NLocInv y (gf (retr (p1nnKq hA δ h0 hmono hD (p1nnQc z)
              ((t4zlR.symm (κ₀ + G x) : ℂ), x) y)))) (Y x) := by
  have hQ := contMDiff_p1nnQc z
  obtain ⟨B, hBo, hB₀, -, X, hXs, hXr⟩ := p1nn_exists_inputs hA δ h0 hmono hD hG h1 As δs h0s
    hmonos hQ hx₀
  set g := p1nnCoef As hQ hg hρ hρs hm
  have hd := isScDomain_famDom (X := EU) hBo
  have hSX : IsScSmooth (famDom EU B) (fun q => p1nsSB GB δs h0s hmonos g 0 (X q)) :=
    IsScSmooth.comp hd (isScDomain_univ _) (isScSmooth_p1nsSB GB δs h0s hmonos g isOpen_univ)
      hXs (mapsTo_univ _ _)
  obtain ⟨hVo, hVs⟩ := p1nn_moved_comp hA δ h0 hmono hD hBo hSX κ₀ hGc hGs
  refine ⟨B, hBo, hB₀, _, hVo, hVs, fun x hx hxB hρ1 hmar => ?_⟩
  set q : ((ScBanach.const ℂ).prod EU) 0 := ((t4zlR.symm (κ₀ + G x) : ℂ), x) with hqdef
  obtain ⟨hXl, hX1, hX2, -⟩ := hXr q hxB
  exact p1nn_SB_isRep GB hQ hg hρ hρs hm hXl hX1 hX2 hρ1
    (fun y => norm_p1nnKE_act hA δ h0 hmono hD q y) hmar

/-- **The output is the new section of the transition** where the height of `μ y` is `≤ h₁`:
for `η'` given by the formula of the transition with a domain map `D` equal to `μ` at `inl y`,
`η'(inl y) = ex_y⁻¹(g(N K(y)))`. -/
theorem p1nn_out_eq_new {Qf : ℂ → S2} {gf : S2 → S2} (q : ((ScBanach.const ℂ).prod EU) 0)
    {η' : Section E2 twoSpheres} {Dm : S22 → S22}
    (hT : ∀ y, η' y = p1NLocInv (p1NFold y)
      (gf (p1NLoc.ex ⟨p1NFold (Dm y), p1NEta hA δ h0 hmono hD q.2 (Dm y)⟩)))
    {y : S2} (hDy : Dm (Sum.inl y) = Sum.inl (p1nnMuQ Qf q.1 y))
    (hy : p1nsHt (p1nnMuQ Qf q.1 y) ≤ p1nnH1) :
    η' (Sum.inl y) = p1NLocInv y (gf (retr (p1nnKq hA δ h0 hmono hD Qf q y))) := by
  have e := hT (Sum.inl y)
  rw [hDy] at e
  rw [e, p1nnKq, p1nn_out_act hA δ h0 hmono hD gf q hy]
  rfl

end Out

/-! ## 4. Witness -/

/-- **Witness**: for `G = 0` and the chart point of `e₁` in the chart at `e₁`, the hypotheses on
`G` and on the chart point of `p1nn_out_moved` hold; `ρ = 0`, `g = id` satisfy theirs
(`p1nn_coef_witness`). -/
theorem p1nn_out_witness {E : ScBanach} (r : ℝ) :
    ContinuousOn (fun _ : E 0 => (0 : E2)) {x | ‖x‖ < r} ∧
      IsScSmooth (F := ScBanach.const E2) {x : E 0 | ‖x‖ < r} (fun _ => (0 : E2)) ∧
      t4zlR.symm (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1) + (fun _ : E 0 => (0 : E2)) 0) ∈
        p1nnLamQ (p1nnQc (pt 1)) := by
  refine ⟨continuousOn_const, ?_, p1nn_muInputs_witness⟩
  have hU : IsScDomain E {x : E 0 | ‖x‖ < r} :=
    p1nsi_isScDomain (isOpen_lt continuous_norm continuous_const)
  exact IsScSmooth.congr hU (fun _ _ => rfl)
    ((ScOperator.zeroOp E (ScBanach.const E2)).isScSmooth hU)

end GWMemoir
