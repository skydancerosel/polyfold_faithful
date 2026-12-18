import GWMemoir.P1CSmTo2
import GWMemoir.P1TSmTo6

/-!
# The corner charts and the smooth chart: the glued map of two necks by one formula

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (p. 50) and
Lemma 3.17 (p. 72), for the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

Over `a₁, a₂ ≠ 0` the glued map of type `11` is `G = ⊕_{a₂}(⊕_{a₁}(u_A, u_B) ∘ M_{c₁}, u_C)`
(`p1cgGl11`, `u = exp_{c.fold}(η)`, `M_{c₁} = p1cgSc a₁`).  On the sphere of type `11`
(coordinates of the ghost `B`):

* where `⟪y, e₂⟫ < 1/2`, `|χ(y)| ≥ 1/3` lies beyond the second neck and `G(y)` is the glued map
  of the first node at `y' = M_{c₁} y`, which in `ℝ³` is
  `p1nsKE β a₁ y' A (nodeSec_G β a₁ ζ₁ y')` (`GWMemoir.P1NSmTo8`, with `ζ₁ = p1cgZeta1 η`);
* where `⟪y, e₂⟫ > 0`, `|χ(y)| < 1` and `G(y) = φ⁻¹(nodeSec_G β a₂ ζ₂ y)` with
  `ζ₂ = p1cgZeta2 η` (`p1cg11_neck2`): both sides of the second node are ghosts.

With `θ₂ = cut(0, 1/2)` of the height (**`p1cst_gl_coe_eq`**):

  `ι G(y) = (1 - θ₂(y)) p1nsKE β a₁ (M_{c₁} y) A Z₁ + θ₂(y) ι φ⁻¹(Z₂)`   (`p1csKE`),

`Z₁ = nodeSec_G β a₁ ζ₁ (M_{c₁} y)`, `Z₂ = nodeSec_G β a₂ ζ₂ y`, for every `A` equal to
`ι η_A(M_{c₁} y)` at height `≤ 4/5`.  The normalized map of `GWMemoir.P1CSmTo1` and the section
part of `τ_C` follow in closed form (**`p1cstNorm_eq_KE`**, **`p1cst_tau_xi_eq_KE`**,
`p1cst_KE_hemi`).

The pointwise function: `p1csYg`, `p1csXg` on `P1csGD = ℂ × S² × Conf₃ × ℝ² × ℝ³ × ℝ² × ℝ²`, the
data `(a₁, y, p, x, A, Z₁, Z₂)`; `M_{c₁}` is the scaling `S_{a₁}` of `GWMemoir.P1TSmTo4`
(**`p1cgSc_eq_S`**), so `(a₁, y) ↦ M_{c₁} y` is jointly `C^∞` (`contMDiffAt_p1cgSc`), and so are
`p1csKE` (**`contMDiffAt_p1csKE`**), `p1csYg`, `p1csXg` where `0 < |a₁| < 1/2`, `p1csKE ≠ 0`
and the normalized point is not orthogonal to `y` (**`contMDiffAt_p1csXg`**).  On the overlap,
`Γ_{y → z} ξ(y)` is `p1csXg` at the actual data (**`p1cst_tcc_xi_eq`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The scaling `M_{c₁}` -/

section Scale

/-- `S_a(-e₂) = -e₂` for `0 < |a| < 1/2`. -/
lemma p1cs_S_neg {a : ℂ} (ha : a ∈ t4kΛ) : p1tsS a (-pt 2) = -pt 2 := by
  by_contra h
  set w := p1tsS a (-pt 2) with hw
  have hc := nodeSa_c_ne_zero a
  have e : w = p1tsS a (nodeU_chart.symm (nodeU_chart w / nodeSa_c a)) := by
    rw [p1tsS_chi ha, mul_div_cancel₀ _ hc, nodeSa_chi_symm_chi h]
  rw [hw] at e
  exact nodeSa_chi_symm_ne _ ((p1tsS a).injective e).symm

/-- **The scaling `M_{c₁} = p1cgSc a₁` is `S_{a₁}`** for `0 < |a₁| < 1/2`. -/
theorem p1cgSc_eq_S {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) : p1cgSc a y = p1tsS a y := by
  by_cases hy : y = -pt 2
  · rw [hy, p1cgSc_neg, p1cs_S_neg ha]
  · rw [← nodeSa_chi_symm_chi hy, p1cgSc_chi, p1tsS_chi ha]

/-- **`(a, y) ↦ M_{c(a)} y` is jointly `C^∞`** on `0 < |a| < 1/2`. -/
theorem contMDiffAt_p1cgSc {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : ℂ × S2 => p1cgSc q.1 q.2) (a, y) := by
  refine (contMDiffAt_p1tsSf ha y).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_t4kΛ.prod isOpen_univ).mem_nhds (mk_mem_prod ha (mem_univ y))] with
    q hq
  rw [p1cgSc_eq_S hq.1, p1tsS_eq_f hq.1]

end Scale

/-! ## 2. The glued map of type `11` by one formula in `ℝ³` -/

section Blend

/-- The cut-off `θ₂ = cut(0, 1/2)` of the height, blending the two necks. -/
abbrev p1csTh2 (y : S2) : ℝ := p1nsCut 0 (1 / 2) y

/-- **The glued map of type `11` by one formula in `ℝ³`**:
`(1 - θ₂(y)) p1nsKE β a (M_{c(a)} y) A Z₁ + θ₂(y) ι φ⁻¹(Z₂)`. -/
def p1csKE (β : ℝ → ℝ) (a : ℂ) (y : S2) (A : E3) (Z₁ Z₂ : E2) : E3 :=
  (1 - p1csTh2 y) • p1nsKE β a (p1cgSc a y) A Z₁ + p1csTh2 y • (((φe).symm Z₂ : S2) : E3)

/-- At positive height, `y ≠ -e₂` and `|χ(y)| ≤ 1`. -/
lemma p1cs_ht_pos {y : S2} (h : 0 < p1nsHt y) : y ≠ -pt 2 ∧ ‖nodeU_chart y‖ ≤ 1 := by
  have hy : y ≠ -pt 2 := fun hy => by rw [hy, p1nsHt_neg_two] at h; linarith
  refine ⟨hy, ?_⟩
  have e := p1nsHt_symm (nodeU_chart y)
  rw [nodeSa_chi_symm_chi hy] at e
  rw [e] at h
  have hd : 0 < 1 + ‖nodeU_chart y‖ ^ 2 := by positivity
  have h1 : 0 < 1 - ‖nodeU_chart y‖ ^ 2 := by
    by_contra hc
    exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hd.le))
  nlinarith [norm_nonneg (nodeU_chart y)]

/-- Below height `1/2`, `y = -e₂` or `y` lies beyond the second neck. -/
lemma p1cs_far2 {a : ℂ} (ha : a ∈ t4kΛ) {y : S2} (h : p1nsHt y < 1 / 2) :
    y = -pt 2 ∨ Real.exp (-Real.pi * glLength a) ≤ ‖nodeU_chart y‖ := by
  by_cases h2 : y = -pt 2
  · exact Or.inl h2
  refine Or.inr ?_
  have hR := Neck.four_lt_glLength ha.1 ha.2
  have he : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-2 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have := p1ns_chi_ge h2 (by linarith)
  linarith [p1ns_exp_lt]

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **The glued map of type `11` in `ℝ³`**: for `0 < |a₁|, |a₂| < 1/2`,
`ι G(y) = p1csKE β a₁ y A Z₁ Z₂` with `Z₁ = nodeSec_G β a₁ ζ₁ (M_{c₁} y)`,
`Z₂ = nodeSec_G β a₂ ζ₂ y` and `A` equal to `ι η_A(M_{c₁} y)` at height `≤ 4/5`. -/
theorem p1cst_gl_coe_eq {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)
    (η : Section E2 chain3.X) (y : S2) {A : E3}
    (hA : p1nsHt (p1cgSc a₁ y) ≤ 4 / 5 →
      A = incD (p1cgSc a₁ y) (η (NTSph.comp chain3.k 0 (p1cgSc a₁ y)))) :
    ((p1cgGl11 (ntExp ntCentre3 p1NLoc η) β a₁ a₂ y : S2) : E3) =
      p1csKE β a₁ y A (nodeSec_G β a₁ (p1cgZeta1 η) (p1cgSc a₁ y))
        (nodeSec_G β a₂ (p1cgZeta2 η) y) := by
  set G : E3 := ((p1cgGl11 (ntExp ntCentre3 p1NLoc η) β a₁ a₂ y : S2) : E3) with hG
  have h1 : p1nsHt y < 1 / 2 →
      p1nsKE β a₁ (p1cgSc a₁ y) A (nodeSec_G β a₁ (p1cgZeta1 η) (p1cgSc a₁ y)) = G := by
    intro h
    rw [hG, p1cg11_eq_10 _ hβ (p1cs_far2 ha₂ h), p1cgGl10_inl, p1cg_W1_eq]
    exact (p1ns_gl_coe_eq hβ ha₁ (p1cgSec1 η) (ζ := p1cgZeta1 η) (fun _ _ => rfl)
      (fun _ => rfl) _ hA).symm
  have h2 : 0 < p1nsHt y → (((φe).symm (nodeSec_G β a₂ (p1cgZeta2 η) y) : S2) : E3) = G := by
    intro h
    obtain ⟨hy, hc⟩ := p1cs_ht_pos h
    rw [hG, p1cg11_neck2 (p1cgRead_loc η) hβ ha₁.1 ha₁.2 a₂ hy hc]
  unfold p1csKE
  by_cases hlo : p1nsHt y < 1 / 2
  · by_cases hhi : 0 < p1nsHt y
    · rw [h1 hlo, h2 hhi, ← add_smul, sub_add_cancel, one_smul]
    · rw [p1csTh2, p1nsCut_eq_zero (by norm_num) (not_lt.1 hhi), h1 hlo]; simp
  · rw [p1csTh2, p1nsCut_eq_one (by norm_num) (not_lt.1 hlo),
      h2 (by linarith [not_lt.1 hlo])]
    simp

include hβ in
/-- **The glued map of type `11` is the normalization of `p1csKE`.** -/
theorem p1cst_gl_eq_retr {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)
    (η : Section E2 chain3.X) (y : S2) {A : E3}
    (hA : p1nsHt (p1cgSc a₁ y) ≤ 4 / 5 →
      A = incD (p1cgSc a₁ y) (η (NTSph.comp chain3.k 0 (p1cgSc a₁ y)))) :
    p1cgGl11 (ntExp ntCentre3 p1NLoc η) β a₁ a₂ y =
      retr (p1csKE β a₁ y A (nodeSec_G β a₁ (p1cgZeta1 η) (p1cgSc a₁ y))
        (nodeSec_G β a₂ (p1cgZeta2 η) y)) := by
  rw [← p1cst_gl_coe_eq hβ ha₁ ha₂ η y hA, retr_coe]

include hβ in
/-- The blended point has norm `1` at the values of `p1cst_gl_coe_eq`. -/
lemma norm_p1csKE {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)
    (η : Section E2 chain3.X) (y : S2) {A : E3}
    (hA : p1nsHt (p1cgSc a₁ y) ≤ 4 / 5 →
      A = incD (p1cgSc a₁ y) (η (NTSph.comp chain3.k 0 (p1cgSc a₁ y)))) :
    ‖p1csKE β a₁ y A (nodeSec_G β a₁ (p1cgZeta1 η) (p1cgSc a₁ y))
        (nodeSec_G β a₂ (p1cgZeta2 η) y)‖ = 1 := by
  rw [← p1cst_gl_coe_eq hβ ha₁ ha₂ η y hA]
  exact norm_eq_of_mem_sphere _

end Blend

/-! ## 3. The normalized map and the section part of the chart map -/

section Tau

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {κ : p1Conf3} {r : ℝ} {hR : P1coRad C κ r}
  {hD : P1csgRad C r} {τ : Equiv.Perm (Fin 3)}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hC : p1cuOb C hβ hR τ ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦC" => p1cstT C h1 hL hβ hR hD τ hC (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- The section `η_x` of a point of the corner chart. -/
abbrev p1cstEta (q : (ΦC).O) : Section E2 chain3.X := ntocEta C (p1cstQ q).1.2

/-- The point `Θ_C y = M_{W_C} y` of the glued sphere. -/
abbrev p1cstTh (q : (ΦC).O) (ha₁ : (p1cstQ q).1.1.1 ≠ 0) (ha₂ : (p1cstQ q).1.1.2 ≠ 0)
    (y : S2) : S2 :=
  p1Mob (p1cstWq τ (p1cstQ q) ha₁ ha₂) y

lemma p1cst_mem_t4kΛ₁ (q : (ΦC).O) (ha₁ : (p1cstQ q).1.1.1 ≠ 0) : (p1cstQ q).1.1.1 ∈ t4kΛ :=
  ⟨ha₁, p1co_half₁ _⟩

lemma p1cst_mem_t4kΛ₂ (q : (ΦC).O) (ha₂ : (p1cstQ q).1.1.2 ≠ 0) : (p1cstQ q).1.1.2 ∈ t4kΛ :=
  ⟨ha₂, p1co_half₂ _⟩

/-- The blended point of a point `q` of the corner chart at `y`, for an `A`-input `Af`. -/
abbrev p1cstKq (q : (ΦC).O) (ha₁ : (p1cstQ q).1.1.1 ≠ 0) (ha₂ : (p1cstQ q).1.1.2 ≠ 0)
    (Af : S2 → E3) (y : S2) : E3 :=
  p1csKE β (p1cstQ q).1.1.1 (p1cstTh q ha₁ ha₂ y)
    (Af (p1cgSc (p1cstQ q).1.1.1 (p1cstTh q ha₁ ha₂ y)))
    (nodeSec_G β (p1cstQ q).1.1.1 (p1cgZeta1 (p1cstEta q))
      (p1cgSc (p1cstQ q).1.1.1 (p1cstTh q ha₁ ha₂ y)))
    (nodeSec_G β (p1cstQ q).1.1.2 (p1cgZeta2 (p1cstEta q)) (p1cstTh q ha₁ ha₂ y))

/-- **The normalized map in closed form**: at `q = ((a₁, a₂), x)`, `a₁, a₂ ≠ 0`,
`M_p⁻¹ u_q M_{W_C}(y) = M_p⁻¹ M_κ N(p1csKE β a₁ (Θ_C y) A Z₁ Z₂)` for every `A` equal to
`ι η_A` at height `≤ 4/5`. -/
theorem p1cstNorm_eq_KE (q : (ΦC).O) (ha₁ : (p1cstQ q).1.1.1 ≠ 0)
    (ha₂ : (p1cstQ q).1.1.2 ≠ 0) (p : p1Conf3) {Af : S2 → E3}
    (hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 →
      Af y = incD y (p1cstEta q (NTSph.comp chain3.k 0 y))) (y : S2) :
    p1cstNorm C κ β τ (p1cstQ q) ha₁ ha₂ p y =
      p1MobInv p (p1Mob κ (retr (p1cstKq q ha₁ ha₂ Af y))) := by
  change p1MobInv p (p1Mob κ (p1cgGl11 (ntExp ntCentre3 C.L (p1cstEta q)) β (p1cstQ q).1.1.1
    (p1cstQ q).1.1.2 (p1cstTh q ha₁ ha₂ y))) = _
  rw [hL, p1cst_gl_eq_retr hβ (p1cst_mem_t4kΛ₁ q ha₁) (p1cst_mem_t4kΛ₂ q ha₂) _ _ (hAf _)]

/-- **The section part of the chart map in closed form**: on the overlap, with
`p = τ_C(q).1`, `ξ(y) = ex_y⁻¹(M_p⁻¹ M_κ N(p1csKE β a₁ (Θ_C y) A Z₁ Z₂))`. -/
theorem p1cst_tau_xi_eq_KE {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) {Af : S2 → E3}
    (hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 →
      Af y = incD y (p1cstEta q (NTSph.comp chain3.k 0 y))) :
    ∃ (ha₁ : (p1cstQ q).1.1.1 ≠ 0) (ha₂ : (p1cstQ q).1.1.2 ≠ 0), ∀ y : S2,
      p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦC Φs q)).1 y =
        ncM_exInv y (p1MobInv (p1nstTau ΦC Φs q).1 (p1Mob κ (retr (p1cstKq q ha₁ ha₂ Af y)))) := by
  obtain ⟨ha₁, ha₂, hxi⟩ := p1cst_tau_xi_apply hr' hrR' h₂ hq
  refine ⟨ha₁, ha₂, fun y => ?_⟩
  rw [hxi y, p1cstNorm_eq_KE q ha₁ ha₂ _ hAf y]

/-- **On the overlap the blended point lies in the hemisphere.** -/
theorem p1cst_KE_hemi {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) {Af : S2 → E3}
    (hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 →
      Af y = incD y (p1cstEta q (NTSph.comp chain3.k 0 y))) :
    ∃ (ha₁ : (p1cstQ q).1.1.1 ≠ 0) (ha₂ : (p1cstQ q).1.1.2 ≠ 0), ∀ y : S2,
      p1MobInv (p1nstTau ΦC Φs q).1 (p1Mob κ (retr (p1cstKq q ha₁ ha₂ Af y))) ∈ ncM_hemi y := by
  obtain ⟨ha₁, ha₂, hh⟩ := p1cst_norm_hemi hr' hrR' h₂ hq
  refine ⟨ha₁, ha₂, fun y => ?_⟩
  rw [← p1cstNorm_eq_KE q ha₁ ha₂ _ hAf y]
  exact hh y

end Tau

/-! ## 4. The pointwise function with the point of the glued sphere as a variable -/

section Gen

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **`p1csKE` is jointly `C^∞`** in `(a, y, A, Z₁, Z₂)` at `0 < |a| < 1/2`. -/
theorem contMDiffAt_p1csKE {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) (A : E3) (Z₁ Z₂ : E2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))))
      𝓘(ℝ, E3) ∞
      (fun q : ℂ × S2 × E3 × E2 × E2 => p1csKE β q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (a, y, A, Z₁, Z₂) := by
  set x₀ : ℂ × S2 × E3 × E2 × E2 := (a, y, A, Z₁, Z₂)
  have hy : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod (𝓘(ℝ, E2).prod
      𝓘(ℝ, E2))))) 𝓘(ℝ, E2) ∞ (fun q : ℂ × S2 × E3 × E2 × E2 => q.2.1) x₀ :=
    contMDiffAt_fst.comp _ contMDiffAt_snd
  have hA : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod (𝓘(ℝ, E2).prod
      𝓘(ℝ, E2))))) 𝓘(ℝ, E3) ∞ (fun q : ℂ × S2 × E3 × E2 × E2 => q.2.2.1) x₀ :=
    contMDiffAt_fst.comp _ (contMDiffAt_snd.comp _ contMDiffAt_snd)
  have hZ1 : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod (𝓘(ℝ, E2).prod
      𝓘(ℝ, E2))))) 𝓘(ℝ, E2) ∞ (fun q : ℂ × S2 × E3 × E2 × E2 => q.2.2.2.1) x₀ :=
    contMDiffAt_fst.comp _ (contMDiffAt_snd.comp _ (contMDiffAt_snd.comp _ contMDiffAt_snd))
  have hZ2 : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod (𝓘(ℝ, E2).prod
      𝓘(ℝ, E2))))) 𝓘(ℝ, E2) ∞ (fun q : ℂ × S2 × E3 × E2 × E2 => q.2.2.2.2) x₀ :=
    contMDiffAt_snd.comp _ (contMDiffAt_snd.comp _ (contMDiffAt_snd.comp _ contMDiffAt_snd))
  have hS : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod (𝓘(ℝ, E2).prod
      𝓘(ℝ, E2))))) 𝓘(ℝ, E2) ∞ (fun q : ℂ × S2 × E3 × E2 × E2 => p1cgSc q.1 q.2.1) x₀ :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (g := fun q : ℂ × S2 => p1cgSc q.1 q.2)
      (f := fun q : ℂ × S2 × E3 × E2 × E2 => (q.1, q.2.1)) x₀ (contMDiffAt_p1cgSc ha y)
      (contMDiffAt_fst.prodMk hy)
  have hin : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod (𝓘(ℝ, E2).prod
      𝓘(ℝ, E2))))) (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))) ∞
      (fun q : ℂ × S2 × E3 × E2 × E2 => (q.1, p1cgSc q.1 q.2.1, q.2.2.1, q.2.2.2.1)) x₀ :=
    contMDiffAt_fst.prodMk (hS.prodMk (hA.prodMk hZ1))
  have hK := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))))
    (g := fun q : ℂ × S2 × E3 × E2 => p1nsKE β q.1 q.2.1 q.2.2.1 q.2.2.2) x₀
    (contMDiffAt_p1nsKE hβ ha.1 _ _ _) hin
  have hθ : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod (𝓘(ℝ, E2).prod
      𝓘(ℝ, E2))))) 𝓘(ℝ) ∞ (fun q : ℂ × S2 × E3 × E2 × E2 => p1csTh2 q.2.1) x₀ :=
    (contMDiff_p1nsCut _ _).contMDiffAt.comp _ hy
  have hN : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod (𝓘(ℝ, E2).prod
      𝓘(ℝ, E2))))) 𝓘(ℝ, E3) ∞
      (fun q : ℂ × S2 × E3 × E2 × E2 => (((φe).symm q.2.2.2.2 : S2) : E3)) x₀ :=
    (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp _
      ((contMDiff_s2_symm (pt 2 : S2)).contMDiffAt.comp _ hZ2)
  exact ((contMDiffAt_const.sub hθ).smul hK).add (hθ.smul hN)

/-- The model of `ℂ × S² × Conf₃ × ℝ² × ℝ³ × ℝ² × ℝ²`. -/
abbrev p1csGM : ModelWithCorners ℝ (ℂ × E2 × (E2 × E2 × E2) × E2 × E3 × E2 × E2)
    (ModelProd ℂ (ModelProd E2 (ModelProd (ModelProd E2 (ModelProd E2 E2))
      (ModelProd E2 (ModelProd E3 (ModelProd E2 E2)))))) :=
  𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (p1I3.prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod
    (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))))))

/-- The pointwise data `(a₁, y, p, x, A, Z₁, Z₂)`. -/
abbrev P1csGD := ℂ × S2 × p1Conf3 × E2 × E3 × E2 × E2

/-- The blended point at the data. -/
abbrev p1csKd (β : ℝ → ℝ) (q : P1csGD) : E3 :=
  p1csKE β q.1 q.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2

variable (β) in
/-- **The normalized point** `M_p⁻¹ M_κ N(p1csKE β a₁ y A Z₁ Z₂)` at the data. -/
def p1csYg (κ : p1Conf3) (q : P1csGD) : S2 :=
  p1MobInv q.2.2.1 (p1Mob κ (retr (p1csKd β q)))

variable (β) in
/-- **The section read in the chart at `z`**: `lbM z x (⟪ι y, Y⟫⁻¹ Y - ι y)`, `Y = p1csYg`,
`y = ψ_z⁻¹(x)`. -/
def p1csXg (κ : p1Conf3) (z : S2) (q : P1csGD) : E2 :=
  lbM z q.2.2.2.1 ((inner ℝ (s2Inc z q.2.2.2.1) ((p1csYg β κ q : S2) : E3))⁻¹ •
    ((p1csYg β κ q : S2) : E3) - s2Inc z q.2.2.2.1)

include hβ in
/-- **The normalized point is jointly `C^∞`** at `0 < |a₁| < 1/2` where `p1csKE ≠ 0`. -/
theorem contMDiffAt_p1csYg (κ : p1Conf3) {q : P1csGD} (ha : q.1 ∈ t4kΛ)
    (hK : p1csKd β q ≠ 0) : ContMDiffAt p1csGM 𝓘(ℝ, E2) ∞ (p1csYg β κ) q := by
  have hθ : ContMDiffAt p1csGM 𝓘(ℝ, E2) ∞ (fun q : P1csGD => q.2.1) q :=
    contMDiffAt_fst.comp q contMDiffAt_snd
  have hA : ContMDiffAt p1csGM 𝓘(ℝ, E3) ∞ (fun q : P1csGD => q.2.2.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q
      (contMDiffAt_snd.comp q contMDiffAt_snd)))
  have hZ1 : ContMDiffAt p1csGM 𝓘(ℝ, E2) ∞ (fun q : P1csGD => q.2.2.2.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q
      (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q contMDiffAt_snd))))
  have hZ2 : ContMDiffAt p1csGM 𝓘(ℝ, E2) ∞ (fun q : P1csGD => q.2.2.2.2.2.2) q :=
    contMDiffAt_snd.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q
      (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q contMDiffAt_snd))))
  have hin : ContMDiffAt p1csGM (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod (𝓘(ℝ, E2).prod
      𝓘(ℝ, E2))))) ∞
      (fun q : P1csGD => (q.1, q.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2)) q :=
    contMDiffAt_fst.prodMk (hθ.prodMk (hA.prodMk (hZ1.prodMk hZ2)))
  have hKE := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod
      (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))))
    (g := fun q : ℂ × S2 × E3 × E2 × E2 => p1csKE β q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) q
    (contMDiffAt_p1csKE hβ ha _ _ _ _) hin
  have hr := ContMDiffAt.comp q (ncM_contMDiffAt_retr hK) hKE
  have hm := ContMDiffAt.comp q ((contMDiff_p1Mob_left κ).contMDiffAt) hr
  have hp : ContMDiffAt p1csGM (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : P1csGD => (q.2.2.1, p1Mob κ (retr (p1csKd β q)))) q :=
    (contMDiffAt_fst.comp q (contMDiffAt_snd.comp q contMDiffAt_snd)).prodMk hm
  have hfin : ContMDiffAt p1csGM 𝓘(ℝ, E2) ∞ ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
      (fun q : P1csGD => (q.2.2.1, p1Mob κ (retr (p1csKd β q))))) q :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) q contMDiff_p1MobInv.contMDiffAt hp
  exact hfin

include hβ in
/-- **The section read in a chart is jointly `C^∞`** where `0 < |a₁| < 1/2`, `p1csKE ≠ 0` and
`Y` is not orthogonal to `ψ_z⁻¹(x)`. -/
theorem contMDiffAt_p1csXg (κ : p1Conf3) (z : S2) {q : P1csGD} (ha : q.1 ∈ t4kΛ)
    (hK : p1csKd β q ≠ 0)
    (hY : inner ℝ (s2Inc z q.2.2.2.1) ((p1csYg β κ q : S2) : E3) ≠ 0) :
    ContMDiffAt p1csGM 𝓘(ℝ, E2) ∞ (p1csXg β κ z) q := by
  have hx : ContMDiffAt p1csGM 𝓘(ℝ, E2) ∞ (fun q : P1csGD => q.2.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q contMDiffAt_snd))
  have hYc : ContMDiffAt p1csGM 𝓘(ℝ, E3) ∞ (fun q : P1csGD => ((p1csYg β κ q : S2) : E3)) q :=
    (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q (contMDiffAt_p1csYg hβ κ ha hK)
  have hw : ContMDiffAt p1csGM 𝓘(ℝ, E2 × E3) ∞
      (fun q : P1csGD => (q.2.2.2.1, ((p1csYg β κ q : S2) : E3))) q :=
    hx.prodMk_space hYc
  have hfin : ContMDiffAt p1csGM 𝓘(ℝ, E2) ∞ ((fun w : E2 × E3 =>
      lbM z w.1 ((inner ℝ (s2Inc z w.1) w.2)⁻¹ • w.2 - s2Inc z w.1)) ∘
      (fun q : P1csGD => (q.2.2.2.1, ((p1csYg β κ q : S2) : E3)))) q :=
    ContMDiffAt.comp q (contDiffAt_p1ns_read z hY).contMDiffAt hw
  exact hfin

end Gen

/-! ## 5. The section of the chart map read in a chart of `S²` -/

section Read

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {κ : p1Conf3} {r : ℝ} {hR : P1coRad C κ r}
  {hD : P1csgRad C r} {τ : Equiv.Perm (Fin 3)}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hC : p1cuOb C hβ hR τ ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦC" => p1cstT C h1 hL hβ hR hD τ hC (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The section of the chart map read in the chart at `z`**: on the overlap, at
`y = ψ_z⁻¹(x)`, `Γ_{y → z} ξ(y) = p1csXg β κ z (a₁, Θ_C y, p, x, A, Z₁, Z₂)`, `p = τ_C(q).1`,
`A = Af(M_{c₁} Θ_C y)`, `Z₁ = nodeSec_G β a₁ ζ₁ (M_{c₁} Θ_C y)`,
`Z₂ = nodeSec_G β a₂ ζ₂ (Θ_C y)`. -/
theorem p1cst_tcc_xi_eq {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) {Af : S2 → E3}
    (hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 →
      Af y = incD y (p1cstEta q (NTSph.comp chain3.k 0 y))) (z : S2) (x : E2) :
    ∃ (ha₁ : (p1cstQ q).1.1.1 ≠ 0) (ha₂ : (p1cstQ q).1.1.2 ≠ 0),
      tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
          ((extChartAt 𝓘(ℝ, E2) z).symm x)
          (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦC Φs q)).1
            ((extChartAt 𝓘(ℝ, E2) z).symm x)) =
        p1csXg β κ z ((p1cstQ q).1.1.1, p1cstTh q ha₁ ha₂ ((extChartAt 𝓘(ℝ, E2) z).symm x),
          (p1nstTau ΦC Φs q).1, x,
          Af (p1cgSc (p1cstQ q).1.1.1 (p1cstTh q ha₁ ha₂ ((extChartAt 𝓘(ℝ, E2) z).symm x))),
          nodeSec_G β (p1cstQ q).1.1.1 (p1cgZeta1 (p1cstEta q))
            (p1cgSc (p1cstQ q).1.1.1 (p1cstTh q ha₁ ha₂ ((extChartAt 𝓘(ℝ, E2) z).symm x))),
          nodeSec_G β (p1cstQ q).1.1.2 (p1cgZeta2 (p1cstEta q))
            (p1cstTh q ha₁ ha₂ ((extChartAt 𝓘(ℝ, E2) z).symm x))) := by
  obtain ⟨ha₁, ha₂, hxi⟩ := p1cst_tau_xi_eq_KE hr' hrR' h₂ hq hAf
  refine ⟨ha₁, ha₂, ?_⟩
  obtain ⟨ha₁', ha₂', hh⟩ := p1cst_KE_hemi hr' hrR' h₂ hq hAf
  have hhemi := hh ((extChartAt 𝓘(ℝ, E2) z).symm x)
  rw [hxi, p1ns_tcc_exInv z x hhemi]
  rfl

end Read

end GWMemoir
