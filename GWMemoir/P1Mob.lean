import GWMemoir.P1MobAlg
import GWMemoir.SphereStability

/-!
# The Möbius map of `S²` with prescribed values at `e₀, e₁, e₂`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 62–70), Definition
3.9 and Proposition 3.12 (p. 70), for Theorem 1.12 (p. 9) with genus `0`, three marked points and
`Q = ℙ¹ = S²` (`S2`, `jStd`).  The domain is `sphere3 = (S², j, (e₀, e₁, e₂), ∅)`
(`GWMemoir.Witnesses`), whose underlying surface is `S2` itself, with `eᵢ = pt i`.  The global
smooth chart near the degree-one holomorphic maps is

  `Ψ_sm(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))`,   `p ∈ Conf₃(S²)`,

where `M_p` is the Möbius map with `M_p(eᵢ) = pᵢ`.  This file constructs `M_p`.

## The construction

`M_p(y) = N(y) / D(y)` is the projective map of `ℝ³` of `GWMemoir.P1MobAlg`, with coefficients
polynomial in `p = (a, b, c)` and `D > 0` on `S²` for distinct `a, b, c` (`p1m_den_pos`: the first
row `(d, ℓ)` of the conformal Lorentz matrix has `d > 0` and `d² − ‖ℓ‖² = λ₀ λ₁ λ₂ > 0`).  Its
inverse is `M_p⁻¹(x) = N'(x)/D'(x)`, from the transpose of the Lorentz matrix.  Both are
restrictions of maps that are `C^∞` jointly in `(p, y)` on `{D ≠ 0}`.

## Main results

* `p1Conf3`: `Conf₃(S²)`, the triples of distinct points, an open subset of `S² × S² × S²` (a
  manifold modelled on `ℝ² × ℝ² × ℝ²`); `p1Pt p i` the `i`-th point, `p1Std = (e₀, e₁, e₂)`.
* `p1Mob p : S² → S²`, `p1MobInv p`, with **`p1Mob_eval`**: `M_p(eᵢ) = pᵢ`;
  `p1MobInv_p1Mob`, `p1Mob_p1MobInv`.
* **`contMDiff_p1Mob`**, **`contMDiff_p1MobInv`**: `(p, y) ↦ M_p(y)` and `(p, x) ↦ M_p⁻¹(x)` are
  `C^∞` on `Conf₃ × S²`.
* **`p1Mob_holo`**: `j(M_p y) ∘ dM_p(y) = dM_p(y) ∘ j(y)`, from the identity
  `M(y) × dM_y(w) = dM_y(y × w)` (`p1m_cross_*`).
* **`p1MobAut p : HolAutS2`**: `M_p` as a holomorphic automorphism of `(S², jStd)`.
* **`p1_holAut_eq_id`**: a holomorphic automorphism fixing `e₀, e₁, e₂` is the identity
  (`eq_id_of_fix` of `GWMemoir.SphereStability`); **`p1Mob_unique`**: `M_p` is the only holomorphic
  automorphism with `eᵢ ↦ pᵢ`; `p1Mob_std`: `M_{(e₀, e₁, e₂)} = id`;
  **`p1Mob_inv_comp_eq_id`**: if `M_p ∘ φ = M_{p'}` for a holomorphic automorphism `φ` fixing
  `e₀, e₁, e₂`, then `p = p'` and `φ = id` (the form used for Proposition 3.12);
  `p1Mob_inj`: `p ↦ M_p` is injective.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. Distinct points of `S²` -/

lemma p1m_norm (y : S2) : ‖(y : E3)‖ = 1 := norm_eq_of_mem_sphere y

/-- `1 − ⟨x, y⟩ = ‖x − y‖² / 2` on `S²`. -/
lemma p1m_one_sub_inner (x y : S2) : 1 - inner ℝ (x : E3) y = ‖(x : E3) - y‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, p1m_norm, p1m_norm]; ring

/-- `1 − ⟨x, y⟩ > 0` for distinct `x, y ∈ S²`. -/
lemma p1m_lam_pos {x y : S2} (h : x ≠ y) : 0 < 1 - inner ℝ (x : E3) y := by
  rw [p1m_one_sub_inner]
  have hne : (x : E3) - y ≠ 0 := sub_ne_zero.2 fun e => h (Subtype.ext e)
  have := norm_pos_iff.2 hne
  positivity

/-- **Lagrange's identity** `‖x‖²‖z‖² − ⟨x, z⟩² = ‖x × z‖²`. -/
lemma p1m_lagrange (x z : E3) :
    inner ℝ x x * inner ℝ z z - inner ℝ x z ^ 2 = inner ℝ (crossL x z) (crossL x z) := by
  simp only [inner_E3, p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two]
  ring

/-- `⟨a, b × c⟩ = ⟨a, (b − a) × (c − a)⟩`. -/
lemma p1m_triple_sub (a b c : E3) :
    inner ℝ a (crossL b c) = inner ℝ a (crossL (b - a) (c - a)) := by
  simp only [inner_E3, p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, PiLp.sub_apply]
  ring

lemma p1m_inner_sub_self (x y : S2) :
    inner ℝ ((y : E3) - x) ((y : E3) - x) = 2 * (1 - inner ℝ (x : E3) y) := by
  rw [real_inner_self_eq_norm_sq, norm_sub_rev, p1m_one_sub_inner]; ring

/-- **`d > 0`** for `a, b, c ∈ S²` with `b ≠ c`: `2d = λ₀ + λ₁ + λ₂ − ⟨a, b × c⟩` and
`⟨a, b × c⟩ ≤ ‖b − a‖ ‖c − a‖ ≤ λ₁ + λ₂`. -/
theorem p1m_dd_pos {a b c : S2} (hbc : b ≠ c) : 0 < p1MDd a b c := by
  set t := inner ℝ (a : E3) (crossL b c)
  set z := crossL ((b : E3) - a) ((c : E3) - a)
  have ht : t = inner ℝ (a : E3) z := p1m_triple_sub _ _ _
  have haa : inner ℝ (a : E3) a = 1 := by rw [real_inner_self_eq_norm_sq, p1m_norm]; norm_num
  have h1 := p1m_lagrange (a : E3) z
  have h2 := p1m_lagrange ((b : E3) - a) ((c : E3) - a)
  have hn1 := real_inner_self_nonneg (x := crossL (a : E3) z)
  have hn2 := real_inner_self_nonneg (x := z)
  have hn3 := real_inner_self_nonneg (x := crossL ((b : E3) - a) ((c : E3) - a))
  rw [p1m_inner_sub_self, p1m_inner_sub_self] at h2
  rw [haa] at h1
  have hl0 := p1m_lam_pos hbc
  have hl1 : 0 ≤ 1 - inner ℝ (a : E3) b := by rw [p1m_one_sub_inner]; positivity
  have hl2 : 0 ≤ 1 - inner ℝ (a : E3) c := by rw [p1m_one_sub_inner]; positivity
  have ht2 : t ^ 2 ≤ 4 * (1 - inner ℝ (a : E3) b) * (1 - inner ℝ (a : E3) c) := by
    rw [ht]; nlinarith [sq_nonneg (inner ℝ ((b : E3) - a) ((c : E3) - a))]
  have htle : t ≤ (1 - inner ℝ (a : E3) b) + (1 - inner ℝ (a : E3) c) := by
    nlinarith [sq_nonneg ((1 - inner ℝ (a : E3) b) - (1 - inner ℝ (a : E3) c))]
  unfold p1MDd
  linarith

/-! ## 2. `Conf₃(S²)` -/

/-- **`Conf₃(S²)`**: the triples `(a, b, c)` of distinct points of `S²`, an open subset of
`S² × S² × S²`. -/
def p1Conf3 : TopologicalSpace.Opens (S2 × S2 × S2) where
  carrier := {p | p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}
  is_open' := (isOpen_ne_fun continuous_fst (continuous_fst.comp continuous_snd)).inter
    ((isOpen_ne_fun continuous_fst (continuous_snd.comp continuous_snd)).inter
      (isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)))

/-- The model of `Conf₃(S²)`: `ℝ² × ℝ² × ℝ²`. -/
abbrev p1I3 : ModelWithCorners ℝ (E2 × E2 × E2) (ModelProd E2 (ModelProd E2 E2)) :=
  𝓘(ℝ, E2).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))

/-- The `i`-th point of a triple. -/
def p1Pt (p : p1Conf3) : Fin 3 → S2 := ![p.1.1, p.1.2.1, p.1.2.2]

@[simp] lemma p1Pt_zero (p : p1Conf3) : p1Pt p 0 = p.1.1 := rfl
@[simp] lemma p1Pt_one (p : p1Conf3) : p1Pt p 1 = p.1.2.1 := rfl
@[simp] lemma p1Pt_two (p : p1Conf3) : p1Pt p 2 = p.1.2.2 := rfl

lemma p1Pt_injective (p : p1Conf3) : Injective (p1Pt p) := by
  obtain ⟨h01, h02, h12⟩ := p.2
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [p1Pt] at h ⊢
  · exact h01 h
  · exact h02 h
  · exact h01 h.symm
  · exact h12 h
  · exact h02 h.symm
  · exact h12 h.symm

/-- **The standard triple `(e₀, e₁, e₂)`**, the marked points of `sphere3`. -/
def p1Std : p1Conf3 :=
  ⟨(pt 0, pt 1, pt 2), fun h => absurd (pt_injective h) (by decide),
    fun h => absurd (pt_injective h) (by decide), fun h => absurd (pt_injective h) (by decide)⟩

section Pos

variable (p : p1Conf3)

/-- `a = p₀` in `ℝ³`. -/
abbrev p1a : E3 := (p.1.1 : E3)
/-- `b = p₁` in `ℝ³`. -/
abbrev p1b : E3 := (p.1.2.1 : E3)
/-- `c = p₂` in `ℝ³`. -/
abbrev p1c : E3 := (p.1.2.2 : E3)

lemma p1m_ha : p1a p 0 ^ 2 + p1a p 1 ^ 2 + p1a p 2 ^ 2 = 1 := S2_sq _
lemma p1m_hb : p1b p 0 ^ 2 + p1b p 1 ^ 2 + p1b p 2 ^ 2 = 1 := S2_sq _
lemma p1m_hc : p1c p 0 ^ 2 + p1c p 1 ^ 2 + p1c p 2 ^ 2 = 1 := S2_sq _

lemma p1m_lam0_pos : 0 < 1 - inner ℝ (p1b p) (p1c p) := p1m_lam_pos p.2.2.2
lemma p1m_lam1_pos : 0 < 1 - inner ℝ (p1a p) (p1c p) := p1m_lam_pos p.2.2.1
lemma p1m_lam2_pos : 0 < 1 - inner ℝ (p1a p) (p1b p) := p1m_lam_pos p.2.1

lemma p1m_dd_pos' : 0 < p1MDd (p1a p) (p1b p) (p1c p) := p1m_dd_pos p.2.2.2

lemma p1m_c2_pos : 0 < p1MC2 (p1a p) (p1b p) (p1c p) :=
  mul_pos (mul_pos (p1m_lam0_pos p) (p1m_lam1_pos p)) (p1m_lam2_pos p)

/-- **`D > 0` on `S²`**: `D(y) = d + ⟨ℓ, y⟩` with `⟨ℓ, y⟩² ≤ ‖ℓ‖² = d² − c² < d²`. -/
theorem p1m_den_pos (y : S2) : 0 < p1MDen (p1a p) (p1b p) (p1c p) y := by
  have hB := p1m_ell_sq (p1m_ha p) (p1m_hb p) (p1m_hc p)
  have hd := p1m_dd_pos' p
  have hc2 := p1m_c2_pos p
  have hy := S2_sq y
  rw [p1MDen_eq_add, p1MDenL_eq]
  set d := p1MDd (p1a p) (p1b p) (p1c p)
  set l0 := 1 - inner ℝ (p1b p) (p1c p) - d
  set l1 := 1 - inner ℝ (p1a p) (p1c p) - d
  set l2 := 1 - inner ℝ (p1a p) (p1b p) - d
  set y0 := (y : E3) 0
  set y1 := (y : E3) 1
  set y2 := (y : E3) 2
  have hcs : (l0 * y0 + l1 * y1 + l2 * y2) ^ 2 ≤ (l0 ^ 2 + l1 ^ 2 + l2 ^ 2) *
      (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) := by
    nlinarith [sq_nonneg (l0 * y1 - l1 * y0), sq_nonneg (l0 * y2 - l2 * y0),
      sq_nonneg (l1 * y2 - l2 * y1)]
  rw [hy, mul_one] at hcs
  nlinarith

/-- **`D' > 0` on `S²`**: `D'(x) = d − ⟨n, x⟩` with `⟨n, x⟩² ≤ ‖n‖² = d² − c² < d²`. -/
theorem p1m_iden_pos (x : S2) : 0 < p1MIDen (p1a p) (p1b p) (p1c p) x := by
  have hC := p1m_nn_sq (p1m_ha p) (p1m_hb p) (p1m_hc p)
  have hd := p1m_dd_pos' p
  have hc2 := p1m_c2_pos p
  have hx := S2_sq x
  unfold p1MIDen
  rw [inner_E3] at hC ⊢
  set d := p1MDd (p1a p) (p1b p) (p1c p)
  set n0 := p1MNn (p1a p) (p1b p) (p1c p) 0
  set n1 := p1MNn (p1a p) (p1b p) (p1c p) 1
  set n2 := p1MNn (p1a p) (p1b p) (p1c p) 2
  set x0 := (x : E3) 0
  set x1 := (x : E3) 1
  set x2 := (x : E3) 2
  have hcs : (n0 * x0 + n1 * x1 + n2 * x2) ^ 2 ≤ (n0 * n0 + n1 * n1 + n2 * n2) *
      (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
    nlinarith [sq_nonneg (n0 * x1 - n1 * x0), sq_nonneg (n0 * x2 - n2 * x0),
      sq_nonneg (n1 * x2 - n2 * x1)]
  rw [hx, mul_one] at hcs
  nlinarith

end Pos

/-! ## 3. The maps -/

/-- `M_p(y) = N(y)/D(y)` as a point of `ℝ³`. -/
def p1MF (p : p1Conf3) (y : E3) : E3 :=
  (p1MDen (p1a p) (p1b p) (p1c p) y)⁻¹ • p1MNum (p1a p) (p1b p) (p1c p) y

/-- `M_p⁻¹(x) = N'(x)/D'(x)` as a point of `ℝ³`. -/
def p1MG (p : p1Conf3) (x : E3) : E3 :=
  (p1MIDen (p1a p) (p1b p) (p1c p) x)⁻¹ • p1MINum (p1a p) (p1b p) (p1c p) x

lemma p1m_norm_div {N : E3} {D : ℝ} (hD : 0 < D) (h : inner ℝ N N = D ^ 2) :
    D⁻¹ • N ∈ Metric.sphere (0 : E3) 1 := by
  have hN : ‖N‖ = D := by
    rw [real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) hD.le).1 h
  rw [mem_sphere_zero_iff_norm, norm_smul, hN, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hD),
    inv_mul_cancel₀ hD.ne']

lemma p1MF_mem (p : p1Conf3) (y : S2) : p1MF p y ∈ Metric.sphere (0 : E3) 1 :=
  p1m_norm_div (p1m_den_pos p y) (p1m_num_sq (p1m_ha p) (p1m_hb p) (p1m_hc p) (S2_sq y))

lemma p1MG_mem (p : p1Conf3) (x : S2) : p1MG p x ∈ Metric.sphere (0 : E3) 1 :=
  p1m_norm_div (p1m_iden_pos p x) (p1m_inum_sq (p1m_ha p) (p1m_hb p) (p1m_hc p) (S2_sq x))

/-- **The Möbius map `M_p : S² → S²`** with `M_p(eᵢ) = pᵢ` (`p1Mob_eval`). -/
def p1Mob (p : p1Conf3) : S2 → S2 := Set.codRestrict (fun y : S2 => p1MF p y) _ (p1MF_mem p)

/-- **The inverse `M_p⁻¹ : S² → S²`.** -/
def p1MobInv (p : p1Conf3) : S2 → S2 := Set.codRestrict (fun x : S2 => p1MG p x) _ (p1MG_mem p)

@[simp] lemma p1Mob_coe (p : p1Conf3) (y : S2) : ((p1Mob p y : S2) : E3) = p1MF p y := rfl
@[simp] lemma p1MobInv_coe (p : p1Conf3) (x : S2) : ((p1MobInv p x : S2) : E3) = p1MG p x := rfl

/-- **`M_p(eᵢ) = pᵢ`.** -/
theorem p1Mob_eval (p : p1Conf3) (i : Fin 3) : p1Mob p (pt i) = p1Pt p i := by
  apply Subtype.ext
  have l0 := (p1m_lam0_pos p).ne'
  have l1 := (p1m_lam1_pos p).ne'
  have l2 := (p1m_lam2_pos p).ne'
  simp only [p1Mob_coe, p1MF]
  fin_cases i
  · have hD : p1MDen (p1a p) (p1b p) (p1c p) (pt 0) = 1 - inner ℝ (p1b p) (p1c p) := by
      simp [p1MDen, pt]
    have hN : p1MNum (p1a p) (p1b p) (p1c p) (pt 0) =
        (1 - inner ℝ (p1b p) (p1c p)) • p1a p := by
      simp [p1MNum, pt]
    simp only [Fin.zero_eta, Fin.isValue]
    rw [hD, hN, smul_smul, inv_mul_cancel₀ l0, one_smul]; rfl
  · have hD : p1MDen (p1a p) (p1b p) (p1c p) (pt 1) = 1 - inner ℝ (p1a p) (p1c p) := by
      simp [p1MDen, pt]
    have hN : p1MNum (p1a p) (p1b p) (p1c p) (pt 1) =
        (1 - inner ℝ (p1a p) (p1c p)) • p1b p := by
      simp [p1MNum, pt]
    simp only [Fin.mk_one, Fin.isValue]
    rw [hD, hN, smul_smul, inv_mul_cancel₀ l1, one_smul]; rfl
  · have hD : p1MDen (p1a p) (p1b p) (p1c p) (pt 2) = 1 - inner ℝ (p1a p) (p1b p) := by
      simp [p1MDen, pt]
    have hN : p1MNum (p1a p) (p1b p) (p1c p) (pt 2) =
        (1 - inner ℝ (p1a p) (p1b p)) • p1c p := by
      simp [p1MNum, pt]
    simp only [Fin.reduceFinMk, Fin.isValue]
    rw [hD, hN, smul_smul, inv_mul_cancel₀ l2, one_smul]; rfl

/-- **`M_p⁻¹ ∘ M_p = id`** (`ΛᵀηΛ = c² η`). -/
theorem p1MobInv_p1Mob (p : p1Conf3) (y : S2) : p1MobInv p (p1Mob p y) = y := by
  apply Subtype.ext
  have ha := p1m_ha p
  have hb := p1m_hb p
  have hc := p1m_hc p
  set D := p1MDen (p1a p) (p1b p) (p1c p) y
  set N := p1MNum (p1a p) (p1b p) (p1c p) y
  set c2 := p1MC2 (p1a p) (p1b p) (p1c p)
  have hD : D ≠ 0 := (p1m_den_pos p y).ne'
  have hc2 : c2 ≠ 0 := (p1m_c2_pos p).ne'
  have e1 : p1MIDen (p1a p) (p1b p) (p1c p) (D⁻¹ • N) = c2 / D := by
    have := p1m_inv_den ha hb hc (y : E3)
    simp only [p1MIDen, inner_smul_right]
    field_simp
    linear_combination this
  have e0 : p1MINum (p1a p) (p1b p) (p1c p) (D⁻¹ • N) 0 = c2 * (y : E3) 0 / D := by
    have := p1m_inv_num_0 ha hb hc (y : E3)
    rw [p1MINum_zero, e1, inner_smul_right]
    field_simp
    linear_combination -this
  have e1' : p1MINum (p1a p) (p1b p) (p1c p) (D⁻¹ • N) 1 = c2 * (y : E3) 1 / D := by
    have := p1m_inv_num_1 ha hb hc (y : E3)
    rw [p1MINum_one, e1, inner_smul_right]
    field_simp
    linear_combination -this
  have e2 : p1MINum (p1a p) (p1b p) (p1c p) (D⁻¹ • N) 2 = c2 * (y : E3) 2 / D := by
    have := p1m_inv_num_2 ha hb hc (y : E3)
    rw [p1MINum_two, e1, inner_smul_right]
    field_simp
    linear_combination -this
  change p1MG p (p1MF p y) = y
  simp only [p1MG, p1MF]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    rw [e1, e0]; field_simp
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    rw [e1, e1']; field_simp
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    rw [e1, e2]; field_simp

/-- **`M_p ∘ M_p⁻¹ = id`** (`ΛηΛᵀ = c² η`). -/
theorem p1Mob_p1MobInv (p : p1Conf3) (x : S2) : p1Mob p (p1MobInv p x) = x := by
  apply Subtype.ext
  have ha := p1m_ha p
  have hb := p1m_hb p
  have hc := p1m_hc p
  set D := p1MIDen (p1a p) (p1b p) (p1c p) x
  set N := p1MINum (p1a p) (p1b p) (p1c p) x
  set c2 := p1MC2 (p1a p) (p1b p) (p1c p)
  have hD : D ≠ 0 := (p1m_iden_pos p x).ne'
  have hc2 : c2 ≠ 0 := (p1m_c2_pos p).ne'
  have e1 : p1MDen (p1a p) (p1b p) (p1c p) (D⁻¹ • N) = c2 / D := by
    have := p1m_fwd_den ha hb hc (x : E3)
    simp only [p1MDen, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  have en : ∀ i : Fin 3, p1MNum (p1a p) (p1b p) (p1c p) (D⁻¹ • N) i =
      p1MNn (p1a p) (p1b p) (p1c p) i * (1 - D⁻¹ * N 0 - D⁻¹ * N 1 - D⁻¹ * N 2) +
        D⁻¹ * N 0 * ((1 - inner ℝ (p1b p) (p1c p)) * p1a p i) +
        D⁻¹ * N 1 * ((1 - inner ℝ (p1a p) (p1c p)) * p1b p i) +
        D⁻¹ * N 2 * ((1 - inner ℝ (p1a p) (p1b p)) * p1c p i) := by
    intro i
    rw [p1MNum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  change p1MF p (p1MG p x) = x
  simp only [p1MF, p1MG]
  ext i
  fin_cases i
  · have := p1m_fwd_num_0 ha hb hc (x : E3)
    simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    rw [e1, en]
    field_simp
    linear_combination this
  · have := p1m_fwd_num_1 ha hb hc (x : E3)
    simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    rw [e1, en]
    field_simp
    linear_combination this
  · have := p1m_fwd_num_2 ha hb hc (x : E3)
    simp only [Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    rw [e1, en]
    field_simp
    linear_combination this

theorem p1MobInv_eval (p : p1Conf3) (i : Fin 3) : p1MobInv p (p1Pt p i) = pt i := by
  rw [← p1Mob_eval p i, p1MobInv_p1Mob]

theorem p1Mob_injective (p : p1Conf3) : Injective (p1Mob p) :=
  LeftInverse.injective (p1MobInv_p1Mob p)

/-! ## 4. Smoothness in `(p, y)` -/

/-- The coordinates `(a, b, c, y) ∈ ℝ³ × ℝ³ × ℝ³ × ℝ³` of `(p, y) ∈ Conf₃ × S²`. -/
def p1MCoord (q : p1Conf3 × S2) : E3 × E3 × E3 × E3 :=
  ((q.1.1.1 : E3), (q.1.1.2.1 : E3), (q.1.1.2.2 : E3), (q.2 : E3))

theorem contMDiff_p1MCoord :
    ContMDiff (p1I3.prod 𝓘(ℝ, E2)) 𝓘(ℝ, E3 × E3 × E3 × E3) ∞ p1MCoord := by
  have hv : ContMDiff (p1I3.prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : p1Conf3 × S2 => (q.1.1 : S2 × S2 × S2)) :=
    contMDiff_subtype_val.comp contMDiff_fst
  have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) := contMDiff_coe_sphere
  refine ContMDiff.prodMk_space (hs.comp (contMDiff_fst.comp hv))
    (ContMDiff.prodMk_space (hs.comp (contMDiff_fst.comp (contMDiff_snd.comp hv)))
      (ContMDiff.prodMk_space (hs.comp (contMDiff_snd.comp (contMDiff_snd.comp hv)))
        (hs.comp contMDiff_snd)))

/-- `(a, b, c, y) ↦ N(y)/D(y)`, `C^∞` where `D ≠ 0`. -/
def p1MFq (q : E3 × E3 × E3 × E3) : E3 :=
  (p1MDen q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹ • p1MNum q.1 q.2.1 q.2.2.1 q.2.2.2

/-- `(a, b, c, x) ↦ N'(x)/D'(x)`, `C^∞` where `D' ≠ 0`. -/
def p1MGq (q : E3 × E3 × E3 × E3) : E3 :=
  (p1MIDen q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹ • p1MINum q.1 q.2.1 q.2.2.1 q.2.2.2

lemma contDiffAt_p1MFq {q : E3 × E3 × E3 × E3} (hq : p1MDen q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ p1MFq q :=
  (p1m_contDiff_den.contDiffAt.inv hq).smul p1m_contDiff_num.contDiffAt

lemma contDiffAt_p1MGq {q : E3 × E3 × E3 × E3} (hq : p1MIDen q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ p1MGq q :=
  (p1m_contDiff_iden.contDiffAt.inv hq).smul p1m_contDiff_inum.contDiffAt

/-- **`(p, y) ↦ M_p(y)` is `C^∞` on `Conf₃ × S²`.** -/
theorem contMDiff_p1Mob :
    ContMDiff (p1I3.prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : p1Conf3 × S2 => p1Mob q.1 q.2) := by
  refine ContMDiff.codRestrict_sphere (n := 2) (f := fun q : p1Conf3 × S2 => p1MF q.1 q.2)
    (fun q => ?_) (fun q => p1MF_mem q.1 q.2)
  have h := (contDiffAt_p1MFq (q := p1MCoord q) (p1m_den_pos q.1 q.2).ne').contMDiffAt.comp q
    (contMDiff_p1MCoord q)
  exact h

/-- **`(p, x) ↦ M_p⁻¹(x)` is `C^∞` on `Conf₃ × S²`.** -/
theorem contMDiff_p1MobInv :
    ContMDiff (p1I3.prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) := by
  refine ContMDiff.codRestrict_sphere (n := 2) (f := fun q : p1Conf3 × S2 => p1MG q.1 q.2)
    (fun q => ?_) (fun q => p1MG_mem q.1 q.2)
  exact (contDiffAt_p1MGq (q := p1MCoord q) (p1m_iden_pos q.1 q.2).ne').contMDiffAt.comp q
    (contMDiff_p1MCoord q)

lemma contMDiff_p1m_pair (p : p1Conf3) :
    ContMDiff 𝓘(ℝ, E2) (p1I3.prod 𝓘(ℝ, E2)) ∞ (fun y : S2 => ((p, y) : p1Conf3 × S2)) :=
  contMDiff_const.prodMk contMDiff_id

theorem contMDiff_p1Mob_left (p : p1Conf3) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1Mob p) := by
  have h : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘ fun y : S2 => ((p, y) : p1Conf3 × S2)) :=
    ContMDiff.comp (I' := p1I3.prod 𝓘(ℝ, E2)) contMDiff_p1Mob (contMDiff_p1m_pair p)
  exact h

theorem contMDiff_p1MobInv_left (p : p1Conf3) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1MobInv p) := by
  have h : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘ fun y : S2 => ((p, y) : p1Conf3 × S2)) :=
    ContMDiff.comp (I' := p1I3.prod 𝓘(ℝ, E2)) contMDiff_p1MobInv (contMDiff_p1m_pair p)
  exact h

/-! ## 5. Holomorphy -/

section Holo

variable (a b c : E3)

/-- The linear part `L` of the numerator, as a continuous linear map. -/
def p1MLc : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
  { toFun := p1MNumL a b c
    map_add' := fun v w => by
      ext i; simp only [PiLp.add_apply, p1MNumL_apply]; ring
    map_smul' := fun s v => by
      ext i; simp only [PiLp.smul_apply, smul_eq_mul, p1MNumL_apply, RingHom.id_apply]; ring }

/-- The linear part `ℓ` of the denominator, as a continuous linear map. -/
def p1MLd : E3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := p1MDenL a b c
    map_add' := fun v w => by simp only [p1MDenL, PiLp.add_apply]; ring
    map_smul' := fun s v => by
      simp only [p1MDenL, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

@[simp] lemma p1MLc_apply (w : E3) : p1MLc a b c w = p1MNumL a b c w := rfl
@[simp] lemma p1MLd_apply (w : E3) : p1MLd a b c w = p1MDenL a b c w := rfl

/-- The derivative of `y ↦ N(y)/D(y)`. -/
theorem hasFDerivAt_p1MF (p : p1Conf3) {y : E3} (hy : p1MDen (p1a p) (p1b p) (p1c p) y ≠ 0) :
    HasFDerivAt (p1MF p)
      (((p1MDen (p1a p) (p1b p) (p1c p) y)⁻¹ • p1MLc (p1a p) (p1b p) (p1c p)) +
        ((-((p1MDen (p1a p) (p1b p) (p1c p) y) ^ 2)⁻¹) • p1MLd (p1a p) (p1b p) (p1c p)).smulRight
          (p1MNum (p1a p) (p1b p) (p1c p) y)) y := by
  set A := p1a p
  set B := p1b p
  set C := p1c p
  have hD : HasFDerivAt (fun y => p1MDen A B C y) (p1MLd A B C) y := by
    have e : (fun y => p1MDen A B C y) = fun y => p1MDd A B C + p1MLd A B C y :=
      funext fun y => p1MDen_eq_add A B C y
    rw [e]
    exact (p1MLd A B C).hasFDerivAt.const_add _
  have hN : HasFDerivAt (fun y => p1MNum A B C y) (p1MLc A B C) y := by
    have e : (fun y => p1MNum A B C y) = fun y => p1MNn A B C + p1MLc A B C y :=
      funext fun y => p1MNum_eq_add A B C y
    rw [e]
    exact (p1MLc A B C).hasFDerivAt.const_add _
  exact ((hasDerivAt_inv hy).comp_hasFDerivAt y hD).smul hN

theorem fderiv_p1MF_apply (p : p1Conf3) {y : E3} (hy : p1MDen (p1a p) (p1b p) (p1c p) y ≠ 0)
    (w : E3) :
    fderiv ℝ (p1MF p) y w =
      (p1MDen (p1a p) (p1b p) (p1c p) y)⁻¹ • p1MNumL (p1a p) (p1b p) (p1c p) w +
      (-((p1MDen (p1a p) (p1b p) (p1c p) y) ^ 2)⁻¹ * p1MDenL (p1a p) (p1b p) (p1c p) w) •
        p1MNum (p1a p) (p1b p) (p1c p) y := by
  rw [(hasFDerivAt_p1MF p hy).fderiv]
  simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, p1MLc_apply, p1MLd_apply, smul_eq_mul]

/-- `N(y) × L w = D(y) L(y × w) − ⟨ℓ, y × w⟩ N(y)` for `y ∈ S²`, `w ⊥ y`. -/
theorem p1m_cross_vec (p : p1Conf3) (y : S2) {w : E3} (hw : inner ℝ (y : E3) w = 0) :
    crossL (p1MNum (p1a p) (p1b p) (p1c p) y) (p1MNumL (p1a p) (p1b p) (p1c p) w) =
      p1MDen (p1a p) (p1b p) (p1c p) y • p1MNumL (p1a p) (p1b p) (p1c p) (crossL y w) -
        p1MDenL (p1a p) (p1b p) (p1c p) (crossL y w) • p1MNum (p1a p) (p1b p) (p1c p) y := by
  have ha := p1m_ha p
  have hb := p1m_hb p
  have hc := p1m_hc p
  have hy := S2_sq y
  rw [inner_E3] at hw
  ext i
  rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  match i with
  | 0 => exact p1m_cross_zero ha hb hc hy hw
  | 1 => exact p1m_cross_one ha hb hc hy hw
  | 2 => exact p1m_cross_two ha hb hc hy hw

/-- **`M(y) × dM_y(w) = dM_y(y × w)`** for `y ∈ S²`, `w ⊥ y`. -/
theorem p1m_cross_deriv (p : p1Conf3) (y : S2) {w : E3} (hw : inner ℝ (y : E3) w = 0) :
    crossL (p1MF p y) (fderiv ℝ (p1MF p) y w) = fderiv ℝ (p1MF p) y (crossL y w) := by
  have hD := (p1m_den_pos p y).ne'
  have hc := p1m_cross_vec p y hw
  rw [fderiv_p1MF_apply p hD, fderiv_p1MF_apply p hD, p1MF]
  set D := p1MDen (p1a p) (p1b p) (p1c p) y
  set N := p1MNum (p1a p) (p1b p) (p1c p) y
  have hNN : crossL N N = 0 := by rw [crossL_apply, cross_self]; rfl
  simp only [map_smul, map_add, FunLike.coe_smul, Pi.smul_apply, hc, hNN, smul_zero, add_zero]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  field_simp
  ring

/-- `ι(M y) ∘ dM_y = dF_y ∘ ι(y)`. -/
theorem incD_p1Mob (p : p1Conf3) (y : S2) (v : E2) :
    incD (p1Mob p y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob p) y v) =
      fderiv ℝ (p1MF p) y (incD y v) := by
  have e : (Subtype.val : S2 → E3) ∘ p1Mob p = p1MF p ∘ Subtype.val := rfl
  have hF : DifferentiableAt ℝ (p1MF p) (y : E3) :=
    (hasFDerivAt_p1MF p (p1m_den_pos p y).ne').differentiableAt
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, E2)) y
    ((contMDiff_coe_sphere (n := 2) (m := ∞) _).mdifferentiableAt (by simp))
    ((contMDiff_p1Mob_left p y).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (I' := 𝓘(ℝ, E3)) y hF.mdifferentiableAt
    ((contMDiff_coe_sphere (n := 2) (m := ∞) y).mdifferentiableAt (by simp))
  rw [e, h2, mfderiv_eq_fderiv] at h1
  exact (congrArg (fun L => L v) h1).symm

/-- **`M_p` is holomorphic**: `j(M_p y) ∘ dM_p(y) = dM_p(y) ∘ j(y)`. -/
theorem p1Mob_holo (p : p1Conf3) (y : S2) (v : E2) :
    jStdMap (p1Mob p y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob p) y v) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob p) y (jStdMap y v) := by
  rw [← retrD_incD (p1Mob p y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob p) y (jStdMap y v)),
    incD_p1Mob]
  change retrD _ (crossL _ (incD _ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob p) y v))) = _
  rw [incD_p1Mob, p1Mob_coe, p1m_cross_deriv p y (inner_incD y v), jStdMap]
  simp only [ContinuousLinearMap.comp_apply]
  rw [incD_retrD_of_perp y (inner_crossL_self _ _)]

end Holo

/-- **`M_p` as a holomorphic automorphism of `(S², jStd)`**, with inverse `M_p⁻¹`. -/
def p1MobAut (p : p1Conf3) : HolAutS2 where
  φ := p1Mob p
  ψ := p1MobInv p
  smooth_φ := contMDiff_p1Mob_left p
  smooth_ψ := contMDiff_p1MobInv_left p
  left := p1MobInv_p1Mob p
  right := p1Mob_p1MobInv p
  holo := p1Mob_holo p

@[simp] lemma p1MobAut_φ (p : p1Conf3) : (p1MobAut p).φ = p1Mob p := rfl
@[simp] lemma p1MobAut_ψ (p : p1Conf3) : (p1MobAut p).ψ = p1MobInv p := rfl

/-! ## 6. Uniqueness -/

/-- The composite `φ₂ ∘ φ₁` of two holomorphic automorphisms. -/
def p1MAutComp (Φ₁ Φ₂ : HolAutS2) : HolAutS2 where
  φ := Φ₂.φ ∘ Φ₁.φ
  ψ := Φ₁.ψ ∘ Φ₂.ψ
  smooth_φ := Φ₂.smooth_φ.comp Φ₁.smooth_φ
  smooth_ψ := Φ₁.smooth_ψ.comp Φ₂.smooth_ψ
  left y := by simp only [Function.comp_apply, Φ₂.left, Φ₁.left]
  right y := by simp only [Function.comp_apply, Φ₁.right, Φ₂.right]
  holo y v := by
    have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ₁.φ y :=
      (Φ₁.smooth_φ y).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ₂.φ (Φ₁.φ y) :=
      (Φ₂.smooth_φ _).mdifferentiableAt (by simp)
    rw [mfderiv_comp y h2 h1]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    rw [Φ₂.holo, Φ₁.holo]
    rfl

/-- A holomorphic automorphism as a diffeomorphism of `S²`. -/
def p1MAutDiffeo (Φ : HolAutS2) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun := Φ.φ
  invFun := Φ.ψ
  left_inv := Φ.left
  right_inv := Φ.right
  contMDiff_toFun := Φ.smooth_φ
  contMDiff_invFun := Φ.smooth_ψ

/-- **A holomorphic automorphism of `(S², jStd)` fixing `e₀, e₁, e₂` is the identity**
(`eq_id_of_fix`: in the chart `σ₁` it is an affine map of `ℂ` fixing `1` and `−i`). -/
theorem p1_holAut_eq_id (Φ : HolAutS2) (hfix : ∀ i, Φ.φ (pt i) = pt i) (y : S2) : Φ.φ y = y :=
  eq_id_of_fix (ψ := p1MAutDiffeo Φ) hfix
    (fun x => ContinuousLinearMap.ext fun v => (Φ.holo x v).symm) y

/-- **Uniqueness of `M_p`**: a holomorphic automorphism `φ` with `φ(eᵢ) = pᵢ` is `M_p`. -/
theorem p1Mob_unique (p : p1Conf3) (Φ : HolAutS2) (h : ∀ i, Φ.φ (pt i) = p1Pt p i) :
    Φ.φ = p1Mob p := by
  have hfix : ∀ i, (p1MAutComp Φ (p1MobAut p).symm).φ (pt i) = pt i := fun i => by
    change p1MobInv p (Φ.φ (pt i)) = pt i
    rw [h i, p1MobInv_eval]
  funext y
  have := p1_holAut_eq_id _ hfix y
  change p1MobInv p (Φ.φ y) = y at this
  calc Φ.φ y = p1Mob p (p1MobInv p (Φ.φ y)) := (p1Mob_p1MobInv p _).symm
    _ = p1Mob p y := by rw [this]

/-- `M_{(e₀, e₁, e₂)} = id`. -/
theorem p1Mob_std (y : S2) : p1Mob p1Std y = y := by
  have h := p1Mob_unique p1Std
    { φ := id, ψ := id, smooth_φ := contMDiff_id, smooth_ψ := contMDiff_id,
      left := fun _ => rfl, right := fun _ => rfl,
      holo := fun y v => by simp [mfderiv_id]; rfl } fun i => by fin_cases i <;> rfl
  exact (congrFun h y).symm

/-- **`M_p⁻¹ ∘ M_{p'}` fixes `eᵢ` only for `p = p'`**: if a holomorphic automorphism `φ` satisfies
`M_{p'} = M_p ∘ φ` and fixes `e₀, e₁, e₂`, then `p = p'` and `φ = id`. -/
theorem p1Mob_inv_comp_eq_id {p p' : p1Conf3} (Φ : HolAutS2) (hfix : ∀ i, Φ.φ (pt i) = pt i)
    (h : ∀ y, p1Mob p (Φ.φ y) = p1Mob p' y) : p = p' ∧ ∀ y, Φ.φ y = y := by
  have hid := p1_holAut_eq_id Φ hfix
  refine ⟨?_, hid⟩
  have hpt : ∀ i, p1Pt p i = p1Pt p' i := fun i => by
    rw [← p1Mob_eval p i, ← p1Mob_eval p' i, ← h, hid]
  apply Subtype.ext
  exact Prod.ext (hpt 0) (Prod.ext (hpt 1) (hpt 2))

/-- **`p ↦ M_p` is injective**: `M_p = M_{p'}` forces `p = p'`. -/
theorem p1Mob_inj {p p' : p1Conf3} (h : ∀ y, p1Mob p y = p1Mob p' y) : p = p' := by
  have hpt : ∀ i, p1Pt p i = p1Pt p' i := fun i => by
    rw [← p1Mob_eval p i, ← p1Mob_eval p' i, h]
  exact Subtype.ext (Prod.ext (hpt 0) (Prod.ext (hpt 1) (hpt 2)))

end GWMemoir
