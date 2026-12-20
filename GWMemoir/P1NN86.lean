import GWMemoir.P1NN85
import GWMemoir.P1NN21

/-!
# Two ghost-bubble charts of one stratum: the main-sphere part for a smooth family of domain maps
# as an sc-smooth map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), Proposition 4.12 and Theorem 5.7, for the
ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.P1NN21` applies the composition operator to the moved sections for the domain maps
`μ_{Q_f(κ)}`, `κ ∈ ℂ`.  Here the same for the family `M_{p(κ)}`, `p : Pa → Conf₃` smooth on an
open `Λ` (`GWMemoir.P1NN83`–`P1NN85`), along an sc-smooth parameter map `x ↦ κf x`:

* `p1nf4EncL`, `p1nf4EncOp`: `(κ, x) ↦ κ ∈ ℝ^d` as an sc-operator;
* **`p1nf4_exists_inputs`**: `(κ, x) ↦ (κ, A, ι Z, 0)` as an sc-smooth map into the inputs of
  the composition operator, near every `κ₀ ∈ Λ`;
* `p1nf4Kq`: the point `K(M y, A(y), Z(y))` at `(κ, x)`;
* **`p1nf4_out_moved`**: along `κf`, an sc-smooth map `x ↦ Y(x)` into the blocks of the atlas of
  `S²` whose value represents `y ↦ ex_y⁻¹(g(N K))` wherever the bump `ρ` is `1` at the parameter
  and the margin `1 + ⟪c(y), g(N K)⟫ ≥ 2m` holds;
* **`p1nf4_out_eq_new`**: where the height of `M y` is `≤ h₁`, this is the new section `η'(y)` of
  the transition (with its formula `η'(y) = ex_y⁻¹(g(ex_{D y} η(D y)))` and `D y = M y`);
* `p1nf4_out_witness`: the hypotheses on the parameter map hold for `κf = 0`.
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

/-! ## 1. The inputs -/

section Inputs

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

variable (Pa) in
/-- The parameter `κ ∈ ℝ^d` of `(κ, x)`, as a continuous linear map. -/
def p1nf4EncL : ((ScBanach.const Pa).prod EU) 0 →L[ℝ] (Fin (Module.finrank ℝ Pa) → ℝ) :=
  (p1nf4Enc (Pa := Pa)).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ Pa (EU 0))

variable (Pa) in
/-- **The parameter as an sc-operator** into the constant sc-Banach space `ℝ^d`. -/
def p1nf4EncOp :
    ScOperator ((ScBanach.const Pa).prod EU) (ScBanach.const (Fin (Module.finrank ℝ Pa) → ℝ)) :=
  IsScOperator.toScOperator (T₀ := p1nf4EncL Pa hA δ h0 hmono hD) fun n =>
    ⟨(p1nf4EncL Pa hA δ h0 hmono hD).comp (((ScBanach.const Pa).prod EU).toBase n), fun x => by
        rw [ScBanach.const_toBase]; rfl⟩

lemma p1nf4EncOp_zero : p1nf4EncOp Pa hA δ h0 hmono hD 0 = p1nf4EncL Pa hA δ h0 hmono hD :=
  IsScOperator.toScOperator_zero _

variable {Λ : Set Pa} (hΛ : IsOpen Λ) {cf : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)

include hG h1 hΛ hcf in
/-- **The inputs as one sc-smooth map**: near every `κ₀ ∈ Λ`, an open `B ∋ κ₀` and a map `X`
into `ℝ^d ⊕ (blocks)³`, sc-smooth on `{(κ, x) : κ ∈ B}`, with `X(κ, x) = (κ, v₁, v₂, 0)`, `v₁`
representing `A = ψ ι η_x ∘ M` and `v₂` representing `ι Z`, `M = M_{p(κ)}`. -/
theorem p1nf4_exists_inputs {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set Pa, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ X : ((ScBanach.const Pa).prod EU) 0 →
          (p1nsX (Module.finrank ℝ Pa) As δs h0s hmonos) 0,
        IsScSmooth (famDom EU B) X ∧
        ∀ q : ((ScBanach.const Pa).prod EU) 0, q.1 ∈ B →
          ((X q).1 : Fin (Module.finrank ℝ Pa) → ℝ) = p1nf4Enc (Pa := Pa) q.1 ∧
          IsRep (A := p1nsCst E3 As) (p1nf4Aq hA δ h0 hmono hD cf q) (X q).2.1 ∧
          IsRep (A := p1nsCst E3 As)
            (fun y => p1nsI23 (p1nf4Zq hA δ h0 hmono hD cf p1nnPhiB q y)) (X q).2.2.1 ∧
          (X q).2.2.2 = 0 := by
  obtain ⟨B₁, hB₁o, hκ₁, hB₁Λ, XA, hXA, hXAr⟩ := p1nf4_exists_muInputs hA δ h0 hmono hD hG h1
    As δs h0s hmonos hΛ hcf hκ₀
  obtain ⟨B₂, hB₂o, hκ₂, -, XZ, hXZ, hXZr⟩ := p1nf4_exists_muZInputs hA δ h0 hmono hD hG h1
    As δs h0s hmonos hΛ hcf p1nnPhiB p1nnPhiB_near hκ₀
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
  have hs0 := (ScOperator.zeroOp ((ScBanach.const Pa).prod EU)
    (blocks (p1nsCst E3 As) δs h0s hmonos)).isScSmooth hd
  have hsl := (p1nf4EncOp Pa hA δ h0 hmono hD).isScSmooth hd
  refine ⟨B₁ ∩ B₂, hBo, ⟨hκ₁, hκ₂⟩, fun κ hκ => hB₁Λ hκ.1,
    scPair (p1nf4EncOp Pa hA δ h0 hmono hD 0) (scPair XA (scPair
      (fun q => p1nsJ δs h0s hmonos 0 (XZ q))
      (ScOperator.zeroOp ((ScBanach.const Pa).prod EU)
        (blocks (p1nsCst E3 As) δs h0s hmonos) 0))),
    hsl.scPair hd (hs1.scPair hd (hs2.scPair hd hs0)), fun q hq => ⟨?_, ?_, ?_, rfl⟩⟩
  · change p1nf4EncOp Pa hA δ h0 hmono hD 0 q = _
    rw [p1nf4EncOp_zero]
    rfl
  · exact hXAr q hq.1
  · exact p1nsJ_isRep (hXZr q hq.2)

end Inputs

/-! ## 2. The new section on the main sphere along a parameter map -/

section Out

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

local notation "EU" => p1NEuSc hA δ h0 hmono hD

variable (cf : Pa → p1Conf3) in
/-- **The point `K(M y, A(y), Z(y))`** at `(κ, x)`, `M = M_{p(κ)}`. -/
def p1nf4Kq (q : ((ScBanach.const Pa).prod EU) 0) (y : S2) : E3 :=
  p1nnKE (p1nf4Mu cf q.1 y) (p1nf4Aq hA δ h0 hmono hD cf q y)
    (p1nf4Zq hA δ h0 hmono hD cf p1nnPhiB q y)

variable {Λ : Set Pa} (hΛ : IsOpen Λ) {cf : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)

include hG h1 hΛ hcf in
/-- **The new section on the main sphere as an sc-smooth map of the old section**: for `κf`
continuous and sc-smooth on an open `U`, `x₀ ∈ U` with `κf x₀ ∈ Λ`, a smooth `g`, a smooth bump
`ρ` supported in `p1nf4LamU Λ` and `m > 0`, there are an open `B ∋ κf x₀` and a map `Y`,
sc-smooth on the open set `V = {x ∈ U, κf x ∈ B}` into the blocks of the atlas of `S²`, such that
at every `x ∈ V` with `ρ = 1` at the parameter and `1 + ⟪c(y), g(N K(y))⟫ ≥ 2m` for all `y`,
`Y(x)` represents `y ↦ ex_y⁻¹(g(N K(y)))`, `K = p1nf4Kq` at `(κf x, x)`. -/
theorem p1nf4_out_moved (GB : GlueData (p1nsCst E3 As)) {gf : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) {ρ : (Fin (Module.finrank ℝ Pa) → ℝ) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1nf4LamU Λ) {m : ℝ} (hm : 0 < m)
    {U : Set (EU 0)} (hUo : IsOpen U) {κf : EU 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {x₀ : EU 0} (hx₀ : κf x₀ ∈ Λ) :
    ∃ B : Set Pa, IsOpen B ∧ κf x₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ Y : EU 0 → (blocks As δs h0s hmonos) 0,
        IsOpen {x : EU 0 | x ∈ U ∧ κf x ∈ B} ∧
        IsScSmooth {x : EU 0 | x ∈ U ∧ κf x ∈ B} Y ∧
        ∀ x : EU 0, x ∈ U → κf x ∈ B → ρ (p1nf4Enc (κf x)) = 1 →
          (∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
            ((gf (retr (p1nf4Kq hA δ h0 hmono hD cf (κf x, x) y)) : S2) : E3)) →
          IsRep (fun y : sphere3.S =>
            p1NLocInv y (gf (retr (p1nf4Kq hA δ h0 hmono hD cf (κf x, x) y)))) (Y x) := by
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
  obtain ⟨hVo, hVs⟩ := p1nf4_moved_comp hA δ h0 hmono hD hBo hSX hUo hκc hκs
  refine ⟨B, hBo, hB₀, hBΛ, _, hVo, hVs, fun x hx hxB hρ1 hmar => ?_⟩
  obtain ⟨hXl, hX1, hX2, -⟩ := hXr (κf x, x) hxB
  have hK := fun y => norm_p1nf4KE_act hA δ h0 hmono hD (cf := cf) (κf x, x) y
  refine p1nf4_SB_isRep (N := fun κ y => p1nf4Mu cf κ y) (κ := κf x)
    (Af := p1nf4Aq hA δ h0 hmono hD cf (κf x, x))
    (Zf := p1nf4Zq hA δ h0 hmono hD cf p1nnPhiB (κf x, x))
    (X := X (κf x, x)) GB hNf hg hρ hρs hm hXl hX1 hX2 hρ1 ?_ ?_
  · have t1 : ((κf x, x) : ((ScBanach.const Pa).prod EU) 0).1 = κf x := rfl
    have t2 : ∀ y, p1nf4Mu cf ((κf x, x) : ((ScBanach.const Pa).prod EU) 0).1 y =
        p1nf4Mu cf (κf x) y := fun y => by rw [t1]
    intro y
    rw [← t2 y]
    exact hK y
  · exact hmar

/-- **The output is the new section of the transition** where the height of `M y` is `≤ h₁`:
for `η'` given by the formula of the transition with a domain map `D` equal to `M` at `inl y`,
`η'(inl y) = ex_y⁻¹(g(N K(y)))`. -/
theorem p1nf4_out_eq_new {gf : S2 → S2} (q : ((ScBanach.const Pa).prod EU) 0)
    {η' : Section E2 twoSpheres} {Dm : S22 → S22}
    (hT : ∀ y, η' y = p1NLocInv (p1NFold y)
      (gf (p1NLoc.ex ⟨p1NFold (Dm y), p1NEta hA δ h0 hmono hD q.2 (Dm y)⟩)))
    {y : S2} (hDy : Dm (Sum.inl y) = Sum.inl (p1nf4Mu cf q.1 y))
    (hy : p1nsHt (p1nf4Mu cf q.1 y) ≤ p1nnH1) :
    η' (Sum.inl y) = p1NLocInv y (gf (retr (p1nf4Kq hA δ h0 hmono hD cf q y))) := by
  have e := hT (Sum.inl y)
  rw [hDy] at e
  rw [e, p1nf4Kq, p1nf4_out_act hA δ h0 hmono hD gf q hy]
  rfl

end Out

/-! ## 3. Witness -/

/-- **Witness**: the parameter map `κf = 0` is continuous and sc-smooth on every ball
`{‖x‖ < r}`, and lies in `Λ = univ`, where the constant family `p1Std` is smooth; `ρ = 0`,
`g = id` satisfy the hypotheses on them (`p1nf4_coef_witness`). -/
theorem p1nf4_out_witness {E : ScBanach} (r : ℝ) :
    IsOpen {x : E 0 | ‖x‖ < r} ∧
      ContinuousOn (fun _ : E 0 => (0 : ℂ × E2)) {x | ‖x‖ < r} ∧
      IsScSmooth (F := ScBanach.const (ℂ × E2)) {x : E 0 | ‖x‖ < r} (fun _ => (0 : ℂ × E2)) ∧
      (fun _ : E 0 => (0 : ℂ × E2)) 0 ∈ (univ : Set (ℂ × E2)) ∧
      ∀ κ ∈ (univ : Set (ℂ × E2)),
        ContMDiffAt 𝓘(ℝ, ℂ × E2) p1I3 ∞ (fun _ : ℂ × E2 => p1Std) κ := by
  have hUo : IsOpen {x : E 0 | ‖x‖ < r} := isOpen_lt continuous_norm continuous_const
  have hU : IsScDomain E {x : E 0 | ‖x‖ < r} := p1nsi_isScDomain hUo
  refine ⟨hUo, continuousOn_const, ?_, mem_univ _, fun _ _ => contMDiffAt_const⟩
  exact IsScSmooth.congr hU (fun _ _ => rfl)
    ((ScOperator.zeroOp E (ScBanach.const (ℂ × E2))).isScSmooth hU)

end GWMemoir
