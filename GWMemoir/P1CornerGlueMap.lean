import GWMemoir.P1CornerGlueOne
import GWMemoir.P1CornerDom
import GWMemoir.NTObjCoreEx

/-!
# The glued maps of the corner charts of `M̄₀,₃(ℙ¹, 1)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13–14: the gluing "at every nodal pair"), Theorem 2.49 (p. 50) and §3.1
(Definition 3.9, p. 70: the family `(a, η) ↦ (S_a, ⊕_a exp_u(η))`), for the corner charts of
`M̄₀,₃(ℙ¹, 1)` on the chain `chain3` of three spheres `A – B – C` (`GWMemoir.P1CornerDom`): the
node `A ∼ B` (main–ghost, parameter `a₁`) and the node `B ∼ C` (ghost–ghost, parameter `a₂`).

Let `u : chain3 → S²` be a map (`u = exp_{c.fold}(η)`, `c = ntCentre3`), `u_A, u_B, u_C` its
components, `r = ntFlip` the half-turn, `c_i = c(a_i)`, `M_c = sdlJ_scale c` (`χ ↦ c χ`) and
`R : χ ↦ 1/χ` (`gwIso_R`, equal to `r`: `p1cg_R_eq_flip`).  The gluing at one node is the
one-node construction `p1NGl` of `GWMemoir.P1NodeGlue` on the pair of the two spheres of the
node (`p1cgW1 = (u_A, u_B)`, `p1cgW2 = (u_B ∘ r, u_C)`), read in the coordinates of the domains
of `GWMemoir.P1CornerDom`:

* type `00`: `u` on `chain3.X`;
* type `10` (`p1cgGl10`): `⊕_{a₁}(u_A, u_B) ∘ M_{c₁}` on the first sphere (the domain point `y`
  is the `Ψ_{a₁}`-coordinate, `Ψ_{a₁} = M_{c₁}⁻¹ ∘ Φ_{a₁}`), `u_C` on the second;
* type `01` (`p1cgGl01`): `u_A` on the first sphere, `⊕_{a₂}(u_B ∘ r, u_C) ∘ R` on the second;
* type `11` (`p1cgGl11`): `⊕_{a₂}(type 10)` on `S²`, the composition `Φ_{a₂} ∘ (Ψ_{a₁} ⊔ id)`
  of `nodeTwo_e`.

The maps of the chart at the centre `M_κ ∘ c.fold` are `p1CMap00/10/01/11 L κ β … η = M_κ ∘ …`
with `u = exp_{c.fold}(η)`, and `p1CMapE00/10/01/11 C κ β … x` for the points `x` of `E_c`.

## Main results

* `p1cg_R_eq_flip` (`R = r`), `p1cgSc_Psi` (`M_{c(a)} ∘ Ψ_a = Φ_a`), `p1cgTheta_Sc`;
* **`p1CMap10_core`**, **`p1CMap01_core`**, **`p1CMap11_core`**: on the cores of the glued
  surfaces (`nodeTwo_Psi`, `nodeSa_Phi`, `gwIso_R`, `nodeTwo_Phi`) each glued map is
  `M_κ ∘ exp_{c.fold}(η) = p1CMap00` at the corresponding point of `chain3`;
* `p1cg10_inner`: in the `Ψ_{a₁}`-coordinate the unit disc around `e₂` carries `u_B ∘ r`;
  `p1cg11_eq_10`, `p1cg11_eq_01`: type `11` is type `10` away from the second neck and the
  second sphere of type `01` on `‖χ‖ ≤ 1`;
* `p1cg_W1_eq`: `p1cgW1 (exp_{c.fold}(η)) = p1NPre L (p1cgSec1 η)`, the map of the one-node
  charts, so the analysis of `GWMemoir.P1NGluReg` applies to the main–ghost node.

The neck formulas, the matching, the continuity and the centre are in
`GWMemoir.P1CornerGlueNeck` and `GWMemoir.P1CornerGlue`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The rotations and scalings of `S²` -/

lemma p1cg_flip_flip (y : S2) : rotS ntFlip (rotS ntFlip y) = y := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [ntFlip_apply]

lemma p1cg_continuous_flip : Continuous (rotS ntFlip) := (contMDiff_rotS ntFlip).continuous

/-- **`R = r`**: the inversion `χ ↦ 1/χ` is the half-turn about the first axis. -/
theorem p1cg_R_eq_flip (y : S2) : gwIso_R y = rotS ntFlip y := by
  by_cases h2 : y = pt 2
  · rw [h2, gwIso_R_pt2, p1cd_flip_pt2]
  · have hR : gwIso_R y ≠ -pt 2 := fun h => h2 (by rw [← gwIso_R_R y, h, gwIso_R_neg_pt2])
    have hr : rotS ntFlip y ≠ -pt 2 := fun h => h2 (by
      rw [← p1cg_flip_flip y, h, ntFlip_rotS_neg_pt2])
    rw [← nodeSa_chi_symm_chi hR, ← nodeSa_chi_symm_chi hr, gwIso_chi_R h2]
    exact congrArg nodeU_chart.symm (nt_holChart_one_eq_rot y)

/-- `M_{c(a)} : χ ↦ c(a) χ`. -/
def p1cgSc (a : ℂ) (y : S2) : S2 := sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a) y

lemma p1cgSc_chi (a w : ℂ) : p1cgSc a (nodeU_chart.symm w) = nodeU_chart.symm (nodeSa_c a * w) :=
  sdlJ_scale_chi _ w

lemma p1cgSc_neg (a : ℂ) : p1cgSc a (-pt 2) = -pt 2 := nodeTwo_scale_neg _ _

lemma p1cgSc_pt2 (a : ℂ) : p1cgSc a (pt 2) = pt 2 := by
  rw [← nodeSa_chi_symm_zero, p1cgSc_chi, mul_zero]

lemma p1cgSc_ne (a : ℂ) {y : S2} (hy : y ≠ -pt 2) : p1cgSc a y ≠ -pt 2 := by
  rw [← nodeSa_chi_symm_chi hy, p1cgSc_chi]; exact nodeSa_chi_symm_ne _

lemma p1cgSc_chi_apply (a : ℂ) {y : S2} (hy : y ≠ -pt 2) :
    nodeU_chart (p1cgSc a y) = nodeSa_c a * nodeU_chart y := by
  rw [← nodeSa_chi_symm_chi hy, p1cgSc_chi, nodeSa_chi_chi_symm, nodeSa_chi_chi_symm]

lemma p1cg_continuous_Sc (a : ℂ) : Continuous (p1cgSc a) :=
  (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).continuous

/-- **`M_{c(a)} ∘ Ψ_a = Φ_a`**: the domain point `Ψ_a(x)` of the first sphere of type `10` is
the point `Φ_a(x)` of the one-node model. -/
lemma p1cgSc_Psi (a : ℂ) (x : nodeU_Sa nodeU_stdDisks (glLength a)) :
    p1cgSc a (nodeTwo_Psi a x) = nodeSa_Phi a x := by
  change p1cgSc a (sdlJ_scale (nodeSa_c a)⁻¹ _ (nodeSa_Phi a x)) = _
  generalize nodeSa_Phi a x = y
  by_cases hy : y = -pt 2
  · rw [hy, nodeTwo_scale_neg, p1cgSc_neg]
  · rw [← nodeSa_chi_symm_chi hy, sdlJ_scale_chi, p1cgSc_chi,
      mul_inv_cancel_left₀ (nodeSa_c_ne_zero a)]

/-- **The partner of `M_{c(a)} y` is `R y`.** -/
lemma p1cgTheta_Sc (a : ℂ) (y : S2) : p1cgTheta a (p1cgSc a y) = gwIso_R y := by
  by_cases hy : y = -pt 2
  · rw [hy, p1cgSc_neg, gwIso_R_neg_pt2, p1cgTheta, gwIso_R_neg_pt2]
    exact p1cgSc_pt2 a
  · by_cases h0 : nodeU_chart y = 0
    · rw [(nodeSa_chi_eq_zero_iff hy).1 h0, p1cgSc_pt2, p1cgTheta_pt2, gwIso_R_pt2]
    · rw [← nodeSa_chi_symm_chi hy, p1cgSc_chi,
        p1cgTheta_chi a (mul_ne_zero (nodeSa_c_ne_zero a) h0), p1cg_R_chi h0,
        div_mul_cancel_left₀ (nodeSa_c_ne_zero a)]

/-! ## 2. The glued maps of a map of the chain -/

section Maps

variable (u : chain3.X.S → S2)

/-- The component `v` of a map of the chain. -/
def p1cgCmp (v : Fin (chain3.k + 1)) (z : S2) : S2 := u (NTSph.comp chain3.k v z)

/-- **The pair at the main–ghost node `A ∼ B`**: `(u_A, u_B)` on `S² ⊔ S²`. -/
def p1cgW1 : twoSpheres.S → S2 := Sum.elim (p1cgCmp u 0) (p1cgCmp u 1)

/-- **The pair at the ghost–ghost node `B ∼ C`**: `(u_B ∘ r, u_C)`, `r(-e₂) = e₂`. -/
def p1cgW2 : twoSpheres.S → S2 := Sum.elim (fun z => p1cgCmp u 1 (rotS ntFlip z)) (p1cgCmp u 2)

variable (β : ℝ → ℝ)

/-- **The glued map of type `10`**: `⊕_{a₁}(u_A, u_B) ∘ M_{c₁}` on the first sphere, `u_C` on
the second. -/
def p1cgGl10 (a₁ : ℂ) : twoSpheres.S → S2 :=
  Sum.elim (fun y => p1NGl β a₁ (p1cgW1 u) (p1cgSc a₁ y)) (p1cgCmp u 2)

/-- **The glued map of type `01`**: `u_A` on the first sphere, `⊕_{a₂}(u_B ∘ r, u_C) ∘ R` on the
second. -/
def p1cgGl01 (a₂ : ℂ) : twoSpheres.S → S2 :=
  Sum.elim (p1cgCmp u 0) (fun y => p1NGl β a₂ (p1cgW2 u) (gwIso_R y))

/-- **The glued map of type `11`**: `⊕_{a₂}` of the map of type `10`, on `S²`. -/
def p1cgGl11 (a₁ a₂ : ℂ) : S2 → S2 := p1NGl β a₂ (p1cgGl10 u β a₁)

@[simp] lemma p1cgGl10_inl (a₁ : ℂ) (y : S2) :
    p1cgGl10 u β a₁ (Sum.inl y) = p1NGl β a₁ (p1cgW1 u) (p1cgSc a₁ y) := rfl

@[simp] lemma p1cgGl10_inr (a₁ : ℂ) (z : S2) : p1cgGl10 u β a₁ (Sum.inr z) = p1cgCmp u 2 z := rfl

@[simp] lemma p1cgGl01_inl (a₂ : ℂ) (z : S2) : p1cgGl01 u β a₂ (Sum.inl z) = p1cgCmp u 0 z := rfl

@[simp] lemma p1cgGl01_inr (a₂ : ℂ) (y : S2) :
    p1cgGl01 u β a₂ (Sum.inr y) = p1NGl β a₂ (p1cgW2 u) (gwIso_R y) := rfl

end Maps

/-! ## 3. The glued maps on the cores -/

/-- `p1NGl β a W y` depends on `W` only through `W(y)` on the first sphere and `W` on the
second. -/
lemma p1cg_gl_congr {β : ℝ → ℝ} (a : ℂ) {W W' : twoSpheres.S → S2} {y : S2}
    (h1 : W (Sum.inl y) = W' (Sum.inl y)) (h2 : ∀ z, W (Sum.inr z) = W' (Sum.inr z)) :
    p1NGl β a W y = p1NGl β a W' y := by
  unfold p1NGl
  split_ifs with h
  · exact h1
  · have hy : y ≠ -pt 2 := fun e => h (Or.inl e)
    rw [p1cg_G_eq β a _ hy, p1cg_G_eq β a _ hy]
    simp only [h1, h2]


section Core

variable (u : chain3.X.S → S2) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ}
  (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2)

include hβ ha0₁ ha₁

/-- Type `10` on the core of `A`. -/
theorem p1cg10_coreA (p : S2) (hp : ¬ nodeSa_disc p) :
    p1cgGl10 u β a₁ (Sum.inl (nodeTwo_Psi a₁ (Sum.inl (nodeSa_core1 p hp)))) = p1cgCmp u 0 p := by
  rw [p1cgGl10_inl, p1cgSc_Psi]
  exact p1cg_gl_core1 hβ ha0₁ ha₁ _ p hp

/-- Type `10` on the core of `B`, where `u_B` avoids `-e₂`. -/
theorem p1cg10_coreB (p : S2) (hp : ¬ nodeSa_disc p) (hB : p1cgCmp u 1 p ≠ -pt 2) :
    p1cgGl10 u β a₁ (Sum.inl (nodeTwo_Psi a₁ (Sum.inl (nodeSa_core2 p hp)))) = p1cgCmp u 1 p := by
  rw [p1cgGl10_inl, p1cgSc_Psi]
  exact p1cg_gl_core2 hβ ha0₁ ha₁ (p1cgW1 u) p hp hB

/-- **Type `10` on the unit disc around `e₂`** of the first sphere: it is `u_B ∘ r`, where that
value avoids `-e₂`. -/
theorem p1cg10_inner {y : S2} (hy : y ≠ -pt 2) (h1 : ‖nodeU_chart y‖ ≤ 1)
    (hB : p1cgCmp u 1 (rotS ntFlip y) ≠ -pt 2) :
    p1cgGl10 u β a₁ (Sum.inl y) = p1cgCmp u 1 (rotS ntFlip y) := by
  have hθ : p1cgTheta a₁ (p1cgSc a₁ y) = rotS ntFlip y := by
    rw [p1cgTheta_Sc, p1cg_R_eq_flip]
  rw [p1cgGl10_inl, p1cg_gl_inner hβ a₁ _ (p1cgSc_ne a₁ hy) ?_ (by rw [hθ]; exact hB), hθ]
  · rfl
  · rw [p1cgSc_chi_apply a₁ hy, norm_mul, nodeSa_norm_c]
    refine le_trans ?_ (p1cg_exp_le' ha0₁ ha₁)
    calc Real.exp (-2 * Real.pi * (glLength a₁ + 2)) * ‖nodeU_chart y‖
        ≤ Real.exp (-2 * Real.pi * (glLength a₁ + 2)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp (-2 * Real.pi * (glLength a₁ + 1)) := by
          rw [mul_one]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

omit ha0₁ ha₁ in
/-- Type `01` on the core of `B` (the first sphere of the one-node model is `B` turned by `r`). -/
theorem p1cg01_coreB (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) (q : S2) (hq : ¬ nodeSa_disc q) :
    p1cgGl01 u β a₂ (Sum.inr (gwIso_R (nodeSa_Phi a₂ (Sum.inl (nodeSa_core1 q hq))))) =
      p1cgCmp u 1 (rotS ntFlip q) := by
  rw [p1cgGl01_inr, gwIso_R_R]
  exact p1cg_gl_core1 hβ ha0₂ ha₂ _ q hq

omit ha0₁ ha₁ in
/-- Type `01` on the core of `C`, where `u_C` avoids `-e₂`. -/
theorem p1cg01_coreC (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) (p : S2) (hp : ¬ nodeSa_disc p)
    (hC : p1cgCmp u 2 p ≠ -pt 2) :
    p1cgGl01 u β a₂ (Sum.inr (gwIso_R (nodeSa_Phi a₂ (Sum.inl (nodeSa_core2 p hp))))) =
      p1cgCmp u 2 p := by
  rw [p1cgGl01_inr, gwIso_R_R]
  exact p1cg_gl_core2 hβ ha0₂ ha₂ (p1cgW2 u) p hp hC

omit ha0₁ ha₁ in
/-- **Type `11` away from the second neck is type `10`**: at `-e₂` and on `e^{-πR₂} ≤ ‖χ‖`. -/
theorem p1cg11_eq_10 {y : S2}
    (h : y = -pt 2 ∨ Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart y‖) :
    p1cgGl11 u β a₁ a₂ y = p1cgGl10 u β a₁ (Sum.inl y) :=
  p1cg_gl_far hβ a₂ _ h

/-- Type `11` on the core of `A`. -/
theorem p1cg11_coreA (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) (p : S2) (hp : ¬ nodeSa_disc p) :
    p1cgGl11 u β a₁ a₂ (nodeTwo_Phi a₁ a₂ (nodeTwo_ptA a₁ a₂ p hp)) = p1cgCmp u 0 p := by
  change p1cgGl11 u β a₁ a₂ (nodeTwo_Psi a₁ (Sum.inl (nodeSa_core1 p hp))) = _
  rw [p1cg11_eq_10 u hβ ?_, p1cg10_coreA u hβ ha0₁ ha₁]
  by_cases hn : p = -pt 2
  · subst hn
    exact Or.inl (nodeTwo_Psi_core1_neg a₁ hp)
  · right
    have hlt := ((nodeSa_not_disc_iff p).1 hp).resolve_left hn
    rw [nodeTwo_Psi_core1 a₁ p hp hn, nodeSa_chi_chi_symm, norm_mul, norm_inv]
    have hc := nodeSa_norm_c_lt ha0₁ ha₁
    have hc0 : 0 < ‖nodeSa_c a₁‖ := norm_pos_iff.2 (nodeSa_c_ne_zero a₁)
    have h1 : 1 ≤ ‖nodeSa_c a₁‖⁻¹ := by
      rw [le_inv_comm₀ one_pos hc0, inv_one]; linarith
    calc Real.exp (-Real.pi * glLength a₂) ≤ Real.exp (-2 * Real.pi) :=
          Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, Neck.four_lt_glLength ha0₂ ha₂])
      _ ≤ ‖nodeU_chart p‖ := hlt.2.le
      _ = 1 * ‖nodeU_chart p‖ := (one_mul _).symm
      _ ≤ ‖nodeSa_c a₁‖⁻¹ * ‖nodeU_chart p‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Type `11` on the core of `B`. -/
theorem p1cg11_coreB (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) (p : S2) (hp : ¬ nodeSa_disc p)
    (hs : Real.exp (-2 * Real.pi) < ‖sig p‖) (hB : p1cgCmp u 1 p ≠ -pt 2) :
    p1cgGl11 u β a₁ a₂ (nodeTwo_Phi a₁ a₂ (nodeTwo_ptB a₁ a₂ p hp hs)) = p1cgCmp u 1 p := by
  change p1cgGl11 u β a₁ a₂ (nodeTwo_Psi a₁ (Sum.inl (nodeSa_core2 p hp))) = _
  rw [p1cg11_eq_10 u hβ ?_, p1cg10_coreB u hβ ha0₁ ha₁ p hp hB]
  right
  rw [nodeTwo_Psi_core2, nodeSa_chi_chi_symm]
  exact (p1cg_exp_le ha0₂ ha₂).trans hs.le

omit ha0₁ ha₁ in
/-- Type `11` on the core of `C`. -/
theorem p1cg11_coreC (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) (p : S2) (hp : ¬ nodeSa_disc p)
    (hC : p1cgCmp u 2 p ≠ -pt 2) :
    p1cgGl11 u β a₁ a₂ (nodeTwo_Phi a₁ a₂ (nodeTwo_ptC a₁ a₂ p hp)) = p1cgCmp u 2 p :=
  p1cg_gl_core2 hβ ha0₂ ha₂ (p1cgGl10 u β a₁) p hp hC

/-- **Type `11` on the unit disc around `e₂` is the second sphere of type `01`**:
`⊕_{a₂}(type 10) = ⊕_{a₂}(u_B ∘ r, u_C)` there. -/
theorem p1cg11_eq_01 {y : S2} (hy : y ≠ -pt 2) (h1 : ‖nodeU_chart y‖ ≤ 1)
    (hB : p1cgCmp u 1 (rotS ntFlip y) ≠ -pt 2) :
    p1cgGl11 u β a₁ a₂ y = p1cgGl01 u β a₂ (Sum.inr (gwIso_R y)) := by
  rw [p1cgGl01_inr, gwIso_R_R]
  exact p1cg_gl_congr a₂ (p1cg10_inner u hβ ha0₁ ha₁ hy h1 hB) fun _ => rfl

end Core

/-! ## 4. The chart maps -/

section Chart

variable (L : LocalAddition E2 S2) (κ : p1Conf3) (β : ℝ → ℝ)

/-- **Type `00`**: `M_κ ∘ exp_{c.fold}(η)` on `chain3.X`. -/
def p1CMap00 (η : Section E2 chain3.X) : chain3.X.S → S2 :=
  fun x => p1Mob κ (ntExp ntCentre3 L η x)

/-- **Type `10`**: `M_κ ∘ p1cgGl10 (exp_{c.fold}(η))` on `p1CDom10`. -/
def p1CMap10 (a₁ : ℂ) (η : Section E2 chain3.X) : twoSpheres.S → S2 :=
  fun x => p1Mob κ (p1cgGl10 (ntExp ntCentre3 L η) β a₁ x)

/-- **Type `01`**: `M_κ ∘ p1cgGl01 (exp_{c.fold}(η))` on `p1CDom01`. -/
def p1CMap01 (a₂ : ℂ) (η : Section E2 chain3.X) : twoSpheres.S → S2 :=
  fun x => p1Mob κ (p1cgGl01 (ntExp ntCentre3 L η) β a₂ x)

/-- **Type `11`**: `M_κ ∘ p1cgGl11 (exp_{c.fold}(η))` on `p1CDom11`. -/
def p1CMap11 (a₁ a₂ : ℂ) (η : Section E2 chain3.X) : S2 → S2 :=
  fun y => p1Mob κ (p1cgGl11 (ntExp ntCentre3 L η) β a₁ a₂ y)

/-- The components of `exp_{c.fold}(η)`: the centre is `id` on `A` and `e₂` on `B`, `C`. -/
lemma p1cg_cmp_eq (η : Section E2 chain3.X) (v : Fin (chain3.k + 1)) (z : S2) :
    p1cgCmp (ntExp ntCentre3 L η) v z = L.ex ⟨ntCentre3.u v z, η (NTSph.comp chain3.k v z)⟩ := by
  change L.ex ⟨ntCentre3.fold (NTSph.comp chain3.k v z), _⟩ = _
  rw [ntCentre3.fold_comp_apply]

lemma p1cg_u_main (z : S2) : ntCentre3.u 0 z = z :=
  congrFun (NTCentre.std_u_main (Finset.mem_singleton_self 0)) z

lemma p1cg_u_ghost {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) : ntCentre3.u v z = pt 2 := by
  rw [ntCentre3.u_ghost (by rw [ntCentre3_main, Finset.mem_singleton]; exact hv)]

lemma p1cg_cmp_main (η : Section E2 chain3.X) (z : S2) :
    p1cgCmp (ntExp ntCentre3 L η) 0 z = L.ex ⟨z, η (NTSph.comp chain3.k 0 z)⟩ := by
  rw [p1cg_cmp_eq, p1cg_u_main]

lemma p1cg_cmp_ghost (η : Section E2 chain3.X) {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    p1cgCmp (ntExp ntCentre3 L η) v z = L.ex ⟨pt 2, η (NTSph.comp chain3.k v z)⟩ := by
  rw [p1cg_cmp_eq, p1cg_u_ghost hv]

/-- The section of `twoSpheres` at the main–ghost node: `(η_A, η_B)`. -/
def p1cgSec1 (η : Section E2 chain3.X) : Section E2 twoSpheres :=
  Sum.elim (fun z => η (NTSph.comp chain3.k 0 z)) (fun z => η (NTSph.comp chain3.k 1 z))

/-- **The pair at the main–ghost node is `exp_{u₀}` of `(η_A, η_B)`**: the one-node map of
`GWMemoir.P1NodeGlue`, so `GWMemoir.P1NGluReg` applies to `p1NGl β a₁ (p1cgW1 u)`. -/
theorem p1cg_W1_eq (η : Section E2 chain3.X) :
    p1cgW1 (ntExp ntCentre3 L η) = p1NPre L (p1cgSec1 η) := by
  funext x
  rcases x with z | z
  · exact p1cg_cmp_main L η z
  · exact p1cg_cmp_ghost L η (by decide) z

/-- **On the cores the map of type `10` is `M_κ ∘ exp_{c.fold}(η)`** on `A`, `B` (where the value
of `B` avoids `-e₂`) and `C`. -/
theorem p1CMap10_core {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ : ℂ} (ha0₁ : a₁ ≠ 0)
    (ha₁ : ‖a₁‖ < 1 / 2) (η : Section E2 chain3.X) :
    (∀ p hp, p1CMap10 L κ β a₁ η (Sum.inl (nodeTwo_Psi a₁ (Sum.inl (nodeSa_core1 p hp)))) =
      p1CMap00 L κ η (NTSph.comp chain3.k 0 p)) ∧
    (∀ p hp, p1cgCmp (ntExp ntCentre3 L η) 1 p ≠ -pt 2 →
      p1CMap10 L κ β a₁ η (Sum.inl (nodeTwo_Psi a₁ (Sum.inl (nodeSa_core2 p hp)))) =
        p1CMap00 L κ η (NTSph.comp chain3.k 1 p)) ∧
    ∀ z, p1CMap10 L κ β a₁ η (Sum.inr z) = p1CMap00 L κ η (NTSph.comp chain3.k 2 z) :=
  ⟨fun p hp => congrArg (p1Mob κ) (p1cg10_coreA _ hβ ha0₁ ha₁ p hp),
    fun p hp hB => congrArg (p1Mob κ) (p1cg10_coreB _ hβ ha0₁ ha₁ p hp hB), fun _ => rfl⟩

/-- **On the cores the map of type `01` is `M_κ ∘ exp_{c.fold}(η)`** on `A`, `B` and `C` (where
the value of `C` avoids `-e₂`). -/
theorem p1CMap01_core {β : ℝ → ℝ} (hβ : IsCutoff β) {a₂ : ℂ} (ha0₂ : a₂ ≠ 0)
    (ha₂ : ‖a₂‖ < 1 / 2) (η : Section E2 chain3.X) :
    (∀ z, p1CMap01 L κ β a₂ η (Sum.inl z) = p1CMap00 L κ η (NTSph.comp chain3.k 0 z)) ∧
    (∀ q hq, p1CMap01 L κ β a₂ η
      (Sum.inr (gwIso_R (nodeSa_Phi a₂ (Sum.inl (nodeSa_core1 q hq))))) =
        p1CMap00 L κ η (NTSph.comp chain3.k 1 (rotS ntFlip q))) ∧
    ∀ p hp, p1cgCmp (ntExp ntCentre3 L η) 2 p ≠ -pt 2 →
      p1CMap01 L κ β a₂ η (Sum.inr (gwIso_R (nodeSa_Phi a₂ (Sum.inl (nodeSa_core2 p hp))))) =
        p1CMap00 L κ η (NTSph.comp chain3.k 2 p) :=
  ⟨fun _ => rfl, fun q hq => congrArg (p1Mob κ) (p1cg01_coreB _ hβ ha0₂ ha₂ q hq),
    fun p hp hC => congrArg (p1Mob κ) (p1cg01_coreC _ hβ ha0₂ ha₂ p hp hC)⟩

/-- **On the cores the map of type `11` is `M_κ ∘ exp_{c.fold}(η)`** on `A`, `B` and `C`, where
the values of `B`, `C` avoid `-e₂`; the points are those of `nodeTwo_Phi` (`Φ_{(a₁, a₂)}`). -/
theorem p1CMap11_core {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0)
    (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) (η : Section E2 chain3.X) :
    (∀ p hp, p1CMap11 L κ β a₁ a₂ η (nodeTwo_Phi a₁ a₂ (nodeTwo_ptA a₁ a₂ p hp)) =
      p1CMap00 L κ η (NTSph.comp chain3.k 0 p)) ∧
    (∀ p hp hs, p1cgCmp (ntExp ntCentre3 L η) 1 p ≠ -pt 2 →
      p1CMap11 L κ β a₁ a₂ η (nodeTwo_Phi a₁ a₂ (nodeTwo_ptB a₁ a₂ p hp hs)) =
        p1CMap00 L κ η (NTSph.comp chain3.k 1 p)) ∧
    ∀ p hp, p1cgCmp (ntExp ntCentre3 L η) 2 p ≠ -pt 2 →
      p1CMap11 L κ β a₁ a₂ η (nodeTwo_Phi a₁ a₂ (nodeTwo_ptC a₁ a₂ p hp)) =
        p1CMap00 L κ η (NTSph.comp chain3.k 2 p) :=
  ⟨fun p hp => congrArg (p1Mob κ) (p1cg11_coreA _ hβ ha0₁ ha₁ ha0₂ ha₂ p hp),
    fun p hp hs hB => congrArg (p1Mob κ) (p1cg11_coreB _ hβ ha0₁ ha₁ ha0₂ ha₂ p hp hs hB),
    fun p hp hC => congrArg (p1Mob κ) (p1cg11_coreC _ hβ ha0₂ ha₂ p hp hC)⟩

end Chart

end GWMemoir
