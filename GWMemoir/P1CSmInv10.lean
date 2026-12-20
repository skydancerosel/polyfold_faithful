import GWMemoir.P1CSmInv9
import GWMemoir.P1TSmInv5
import GWMemoir.P1CptFam

/-!
# The inverse of the corner chart map into the smooth chart: the two gluing parameters read from
two points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

The domain map `Θ_C(a₁, a₂) = S_{a₁} ∘ M_{W(a₂)}` sends `eᵢ` to `χ⁻¹(c₁ g(τ i))`,
`g = (c₂, -i c₂, 1)`, `cₖ = c(aₖ)` (`p1Pt_p1csW`, `p1tsS_chi`).  For a pair `y = (y₀, y₁)` the
parameters with `Θ_C(a₁, a₂)(yⱼ) = eⱼ` (`j = 0, 1`) are read with the pair solver of
`GWMemoir.P1CptFam`: with `iⱼ = τ⁻¹ j`,

* `c = c₁ c₂ = p1cfC (y₀, y₁, e_{i₀}) e_{i₁}` and `Q = p1cfQ …`, so that `M = M_{(y₀, y₁, Q)}`
  sends `χ⁻¹ c`, `χ⁻¹(-i c)` to `e_{i₀}`, `e_{i₁}` (`p1crC`, `p1crQ`, `p1crM`);
* `c₁ = χ(M⁻¹ e_{i₂})`, `c₂ = c/c₁` (`p1crC1`, `p1crC2`), and `aₖ = μₖ(κ(cₖ))` for local inverses
  `μₖ` of `a ↦ κ(c(a))` (`p1crAK`).

* **`p1crAK_spec`**: on the open set `p1crGood τ T₁ T₂` (`isOpen_p1crGood`), `Θ_C(a₁, a₂) = M⁻¹`,
  so `Θ_C(a₁, a₂)⁻¹(eⱼ) = yⱼ`;
* **`p1crYs_good`**, **`p1crAK_Ys`**: at `y = (Θ_C⁻¹ e₀, Θ_C⁻¹ e₁)` the reading gives back
  `(a₁, a₂)`;
* **`contMDiffAt_p1crAK`**, **`contDiffOn_p1crAE`**: the reading is `C^∞` on `p1crGood`, and in
  the chart coordinates of two discs (`p1crLam`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The square root and `κ⁻¹` are `C^∞` -/

theorem contDiffAt_p1cfKInv {κ : ℂ} (hκ : ‖κ‖ < 1) : ContDiffAt ℝ ∞ p1cfKInv κ := by
  have hw : (1 - κ ^ 2) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (p1cf_re_one_sub_sq hκ))
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => 1 - z ^ 2) κ :=
    contDiffAt_const.sub (contDiffAt_id.pow 2)
  have hl : ContDiffAt ℝ ∞ Complex.log (1 - κ ^ 2) :=
    (Complex.contDiffAt_log hw).restrict_scalars ℝ
  have he : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp (𝕜 := ℝ)
  have hlc : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.log (1 - z ^ 2)) κ :=
    ContDiffAt.comp (g := Complex.log) κ hl h1
  have hs0 : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.exp (Complex.log (1 - z ^ 2) * (2 : ℂ)⁻¹)) κ :=
    he.contDiffAt.comp κ (hlc.mul (contDiffAt_const (c := (2 : ℂ)⁻¹)))
  have hs : ContDiffAt ℝ ∞ (fun z : ℂ => p1cfSq (1 - z ^ 2)) κ :=
    hs0.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [p1cfSq, div_eq_mul_inv])
  have hd : ContDiffAt ℝ ∞ (fun z : ℂ => 1 + p1cfSq (1 - z ^ 2)) κ := contDiffAt_const.add hs
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.I * z) κ := contDiffAt_const.mul contDiffAt_id
  refine (hn.mul (hd.inv (p1cf_one_add_sq_ne hκ))).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  simp [p1cfKInv, div_eq_mul_inv]

/-! ## 2. The reading -/

section Read

variable (τ : Equiv.Perm (Fin 3))

open Classical in
/-- A triple of points of `S²` as a point of `Conf₃` (the standard triple off `Conf₃`). -/
def p1crCf (u : S2 × S2 × S2) : p1Conf3 := if h : u ∈ p1Conf3 then ⟨u, h⟩ else p1Std

lemma p1crCf_of {u : S2 × S2 × S2} (h : u ∈ p1Conf3) : p1crCf u = ⟨u, h⟩ := by
  classical
  unfold p1crCf; rw [dif_pos h]

/-- The triple `(y₀, y₁, e_{i₀})`, `i₀ = τ⁻¹ 0`. -/
def p1crX (y : S2 × S2) : S2 × S2 × S2 := (y.1, y.2, pt (τ.symm 0))

/-- The cross-ratio coordinate of the pair solver. -/
def p1crK (y : S2 × S2) : ℂ := p1cfK (p1crX τ y) (pt (τ.symm 1))

/-- `c = c₁ c₂`. -/
def p1crC (y : S2 × S2) : ℂ := p1cfC (p1crX τ y) (pt (τ.symm 1))

/-- `Q = M(e₂)`. -/
def p1crQ (y : S2 × S2) : S2 := p1cfQ (p1crX τ y) (pt (τ.symm 1))

/-- `M = M_{(y₀, y₁, Q)}`. -/
def p1crM (y : S2 × S2) : p1Conf3 := p1crCf (y.1, y.2, p1crQ τ y)

/-- `c₁ = χ(M⁻¹ e_{i₂})`. -/
def p1crC1 (y : S2 × S2) : ℂ := nodeU_chart (p1MobInv (p1crM τ y) (pt (τ.symm 2)))

/-- `c₂ = c/c₁`. -/
def p1crC2 (y : S2 × S2) : ℂ := p1crC τ y / p1crC1 τ y

/-- **The two gluing parameters read from `y`**: `aₖ = μₖ(κ(cₖ))`. -/
def p1crAK (μ₁ μ₂ : ℂ → ℂ) (y : S2 × S2) : ℂ × ℂ :=
  (μ₁ (nodeSa_kappa (p1crC1 τ y)), μ₂ (nodeSa_kappa (p1crC2 τ y)))

/-- **The open set on which the parameters are read.** -/
def p1crGood (T₁ T₂ : Set ℂ) : Set (S2 × S2) :=
  {y | p1cfGood (1 / 4) (p1crX τ y) (pt (τ.symm 1)) ∧
    p1MobInv (p1crM τ y) (pt (τ.symm 2)) ≠ -pt 2 ∧ p1crC1 τ y ≠ 0 ∧ ‖p1crC1 τ y‖ < 1 ∧
    nodeSa_kappa (p1crC1 τ y) ∈ T₁ ∧ ‖p1crC2 τ y‖ < 1 ∧ nodeSa_kappa (p1crC2 τ y) ∈ T₂}

/-- `Θ_C(a₁, a₂)` as a holomorphic automorphism. -/
def p1crThAut {a₁ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (a₂ : ℂ) : HolAutS2 :=
  p1MAutComp (p1MobAut (p1csW τ a₂)) (p1tsSAut ha₁)

lemma p1crThAut_φ {a₁ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (a₂ : ℂ) (y : S2) :
    (p1crThAut τ ha₁ a₂).φ y = p1csThm τ a₁ a₂ y := by
  change (p1tsSAut ha₁).φ (p1Mob (p1csW τ a₂) y) = _
  rw [p1tsSAut_φ]
  rfl

variable {τ}

/-- **`Θ_C(eᵢ) = χ⁻¹(c₁ g(τ i))`.** -/
lemma p1cr_thm_pt {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) (i : Fin 3) :
    p1csThm τ a₁ a₂ (pt i) =
      nodeU_chart.symm (nodeSa_c a₁ * p1cstG (nodeSa_c a₂) (τ i)) := by
  rw [p1csThm, p1csTh, p1Mob_eval, p1Pt_p1csW τ ha₂, p1tsS_chi ha₁]

variable {μ₁ μ₂ : ℂ → ℂ} {S₁ S₂ T₁ T₂ : Set ℂ}

/-- **On `p1crGood` the parameters invert the two points**: `aₖ ∈ Sₖ` and
`Θ_C(a₁, a₂)⁻¹(eⱼ) = yⱼ`. -/
theorem p1crAK_spec (hS₁ : S₁ ⊆ t4kΛ) (hS₂ : S₂ ⊆ t4kΛ) (hμT₁ : MapsTo μ₁ T₁ S₁)
    (hμT₂ : MapsTo μ₂ T₂ S₂) (hμ₁ : ∀ k ∈ T₁, t4γLam (μ₁ k) = k)
    (hμ₂ : ∀ k ∈ T₂, t4γLam (μ₂ k) = k) {y : S2 × S2} (hy : y ∈ p1crGood τ T₁ T₂) :
    (p1crAK τ μ₁ μ₂ y).1 ∈ S₁ ∧ (p1crAK τ μ₁ μ₂ y).2 ∈ S₂ ∧
      p1csThi τ (p1crAK τ μ₁ μ₂ y).1 (p1crAK τ μ₁ μ₂ y).2 (pt 0) = y.1 ∧
      p1csThi τ (p1crAK τ μ₁ μ₂ y).1 (p1crAK τ μ₁ μ₂ y).2 (pt 1) = y.2 := by
  obtain ⟨hG, hM2, hC10, hC1, hk1, hC2, hk2⟩ := hy
  set a₁ := (p1crAK τ μ₁ μ₂ y).1 with ha₁_def
  set a₂ := (p1crAK τ μ₁ μ₂ y).2 with ha₂_def
  have ha₁S : a₁ ∈ S₁ := hμT₁ hk1
  have ha₂S : a₂ ∈ S₂ := hμT₂ hk2
  have ha₁Λ : a₁ ∈ t4kΛ := hS₁ ha₁S
  have ha₂Λ : a₂ ∈ t4kΛ := hS₂ ha₂S
  have hc₁ : nodeSa_c a₁ = p1crC1 τ y := by
    refine nodeSa_kappa_injOn ((nodeSa_norm_c_lt ha₁Λ.1 ha₁Λ.2).trans (by norm_num)) hC1 ?_
    rw [← p1tv_lam_eq ha₁Λ.1]
    exact hμ₁ _ hk1
  have hc₂ : nodeSa_c a₂ = p1crC2 τ y := by
    refine nodeSa_kappa_injOn ((nodeSa_norm_c_lt ha₂Λ.1 ha₂Λ.2).trans (by norm_num)) hC2 ?_
    rw [← p1tv_lam_eq ha₂Λ.1]
    exact hμ₂ _ hk2
  obtain ⟨-, hQc', hM0, hM1, -⟩ := p1cf_pair_spec (le_refl _) hG
  have hQc : (y.1, y.2, p1crQ τ y) ∈ p1Conf3 := hQc'
  have hM : p1crM τ y = ⟨(y.1, y.2, p1crQ τ y), hQc⟩ := p1crCf_of hQc
  have hmob : ∀ w, p1cfMob (y.1, y.2, p1crQ τ y) w = p1Mob (p1crM τ y) w := fun w => by
    rw [p1cfMob_of hQc, hM]
  set Φ := p1MAutComp (p1crThAut τ ha₁Λ a₂) (p1MobAut (p1crM τ y))
  have hΦ : ∀ w, Φ.φ w = p1Mob (p1crM τ y) (p1csThm τ a₁ a₂ w) := fun w => by
    change p1Mob (p1crM τ y) ((p1crThAut τ ha₁Λ a₂).φ w) = _
    rw [p1crThAut_φ]
  have hcc : nodeSa_c a₁ * nodeSa_c a₂ = p1crC τ y := by
    rw [hc₁, hc₂, p1crC2, mul_div_cancel₀ _ hC10]
  have hfix' : ∀ j : Fin 3, Φ.φ (pt (τ.symm j)) = pt (τ.symm j) := by
    intro j
    rw [hΦ, p1cr_thm_pt ha₁Λ ha₂Λ, Equiv.apply_symm_apply]
    fin_cases j
    · have e : nodeSa_c a₁ * p1cstG (nodeSa_c a₂) 0 = p1crC τ y := by
        rw [← hcc]; rfl
      rw [show ((⟨0, by decide⟩ : Fin 3)) = 0 from rfl, e, ← hmob]
      exact hM0
    · have e : nodeSa_c a₁ * p1cstG (nodeSa_c a₂) 1 = -Complex.I * p1crC τ y := by
        rw [← hcc]
        change nodeSa_c a₁ * (-Complex.I * nodeSa_c a₂) = _
        ring
      rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, e, ← hmob]
      exact hM1
    · have e : nodeSa_c a₁ * p1cstG (nodeSa_c a₂) 2 = p1crC1 τ y := by
        rw [← hc₁]
        change nodeSa_c a₁ * 1 = _
        rw [mul_one]
      rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, e, p1crC1, nodeSa_chi_symm_chi hM2,
        p1Mob_p1MobInv]
  have hfix : ∀ i : Fin 3, Φ.φ (pt i) = pt i := fun i => by
    have := hfix' (τ i)
    rwa [Equiv.symm_apply_apply] at this
  have hid := p1_holAut_eq_id Φ hfix
  have hj : ∀ j : Fin 3, p1csThi τ a₁ a₂ (pt j) = p1Pt (p1crM τ y) j := fun j => by
    have e := hid (p1csThi τ a₁ a₂ (pt j))
    rw [hΦ, p1csThm_p1csThi, p1Mob_eval] at e
    exact e.symm
  refine ⟨ha₁S, ha₂S, ?_, ?_⟩
  · rw [hj 0, hM]; rfl
  · rw [hj 1, hM]; rfl

/-- **The points `(Θ_C⁻¹ e₀, Θ_C⁻¹ e₁)`.** -/
def p1crYs (τ : Equiv.Perm (Fin 3)) (a₁ a₂ : ℂ) : S2 × S2 :=
  (p1csThi τ a₁ a₂ (pt 0), p1csThi τ a₁ a₂ (pt 1))

lemma p1csThi_injective (a₁ a₂ : ℂ) : Injective (p1csThi τ a₁ a₂) := fun u v e => by
  rw [← p1csThm_p1csThi τ a₁ a₂ u, e, p1csThm_p1csThi]

/-- `Θ_C⁻¹ = M_{Θ_C⁻¹(e)}`. -/
lemma p1cr_thi_mob {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) :
    ∃ Q : p1Conf3, (∀ i, p1Pt Q i = p1csThi τ a₁ a₂ (pt i)) ∧
      ∀ w, p1Mob Q w = p1csThi τ a₁ a₂ w := by
  have hinj := p1csThi_injective (τ := τ) a₁ a₂
  set f : Fin 3 → S2 := fun i => p1csThi τ a₁ a₂ (pt i)
  have hf : Injective f := hinj.comp pt_injective
  refine ⟨p1nsiC3 f, p1Pt_p1nsiC3 hf, fun w => ?_⟩
  set Φ := (p1crThAut τ ha₁ a₂).symm
  have hΦ : ∀ w, Φ.φ w = p1csThi τ a₁ a₂ w := fun w => by
    have e := (p1crThAut τ ha₁ a₂).right w
    change (p1crThAut τ ha₁ a₂).φ (Φ.φ w) = w at e
    rw [p1crThAut_φ] at e
    calc Φ.φ w = p1csThi τ a₁ a₂ (p1csThm τ a₁ a₂ (Φ.φ w)) := (p1csThi_p1csThm τ a₁ a₂ _).symm
      _ = p1csThi τ a₁ a₂ w := by rw [e]
  have hu := p1Mob_unique (p1nsiC3 f) Φ fun i => by rw [hΦ, p1Pt_p1nsiC3 hf]
  rw [← hu, hΦ]

/-- **At `(Θ_C⁻¹ e₀, Θ_C⁻¹ e₁)` the pair is good and the read constants are `c(a₁)`, `c(a₂)`.** -/
theorem p1crYs_good {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) (hT₁ : t4γLam a₁ ∈ T₁)
    (hT₂ : t4γLam a₂ ∈ T₂) :
    p1crYs τ a₁ a₂ ∈ p1crGood τ T₁ T₂ ∧ p1crC1 τ (p1crYs τ a₁ a₂) = nodeSa_c a₁ ∧
      p1crC2 τ (p1crYs τ a₁ a₂) = nodeSa_c a₂ := by
  obtain ⟨Q, hQp, hQm⟩ := p1cr_thi_mob (τ := τ) (a₂ := a₂) ha₁
  set c := nodeSa_c a₁ * nodeSa_c a₂ with hc_def
  have hn1 := p1ci_norm_c_le ha₁
  have hn2 := p1ci_norm_c_le ha₂
  have hep : Real.exp (-2 * Real.pi) < 1 / 4 := by
    have h1 := Real.add_one_le_exp (2 * Real.pi)
    have h2 : (4 : ℝ) < Real.exp (2 * Real.pi) := by linarith [Real.pi_gt_three]
    have h3 : Real.exp (-2 * Real.pi) * Real.exp (2 * Real.pi) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith [Real.exp_pos (-2 * Real.pi)]
  have hcn : ‖c‖ < 1 / 16 := by
    rw [hc_def, norm_mul]
    nlinarith [norm_nonneg (nodeSa_c a₁), norm_nonneg (nodeSa_c a₂)]
  have hc4 : ‖c‖ < 1 / 4 := hcn.trans (by norm_num)
  have hk : ‖nodeSa_kappa c‖ < 1 / 4 := by
    have := p1cf_norm_kappa_le hc4
    nlinarith [norm_nonneg c]
  obtain ⟨hG, hC, hQ⟩ := p1cf_good_roundtrip Q hc4 hk
  -- the points
  have hth : ∀ i, p1csThi τ a₁ a₂ (nodeU_chart.symm (nodeSa_c a₁ * p1cstG (nodeSa_c a₂) (τ i))) =
      pt i := fun i => by
    rw [← p1cr_thm_pt ha₁ ha₂, p1csThi_p1csThm]
  have hx0 : p1Mob Q (nodeU_chart.symm c) = pt (τ.symm 0) := by
    rw [hQm, ← hth (τ.symm 0), Equiv.apply_symm_apply]; rfl
  have hx1 : p1Mob Q (nodeU_chart.symm (-Complex.I * c)) = pt (τ.symm 1) := by
    rw [hQm, ← hth (τ.symm 1), Equiv.apply_symm_apply]
    congr 2
    change -Complex.I * (nodeSa_c a₁ * nodeSa_c a₂) = nodeSa_c a₁ * (-Complex.I * nodeSa_c a₂)
    ring
  have hX : (Q.1.1, Q.1.2.1, p1Mob Q (nodeU_chart.symm c)) = p1crX τ (p1crYs τ a₁ a₂) := by
    rw [hx0]
    have e0 : Q.1.1 = p1csThi τ a₁ a₂ (pt 0) := hQp 0
    have e1 : Q.1.2.1 = p1csThi τ a₁ a₂ (pt 1) := hQp 1
    rw [e0, e1]; rfl
  rw [hX, hx1] at hG hC hQ
  have hM : p1crM τ (p1crYs τ a₁ a₂) = Q := by
    have hmem : ((p1crYs τ a₁ a₂).1, (p1crYs τ a₁ a₂).2, p1crQ τ (p1crYs τ a₁ a₂)) ∈ p1Conf3 := by
      have e : ((p1crYs τ a₁ a₂).1, (p1crYs τ a₁ a₂).2, p1crQ τ (p1crYs τ a₁ a₂)) = Q.1 := by
        change (p1csThi τ a₁ a₂ (pt 0), p1csThi τ a₁ a₂ (pt 1),
          p1cfQ (p1crX τ (p1crYs τ a₁ a₂)) (pt (τ.symm 1))) = Q.1
        rw [hQ, ← hQp 0, ← hQp 1]; rfl
      rw [e]; exact Q.2
    rw [p1crM, p1crCf_of hmem]
    apply Subtype.ext
    change (p1csThi τ a₁ a₂ (pt 0), p1csThi τ a₁ a₂ (pt 1),
      p1cfQ (p1crX τ (p1crYs τ a₁ a₂)) (pt (τ.symm 1))) = Q.1
    rw [hQ, ← hQp 0, ← hQp 1]; rfl
  have hMi : p1MobInv (p1crM τ (p1crYs τ a₁ a₂)) (pt (τ.symm 2)) =
      nodeU_chart.symm (nodeSa_c a₁) := by
    rw [hM]
    have e := hth (τ.symm 2)
    rw [Equiv.apply_symm_apply] at e
    have e' : p1cstG (nodeSa_c a₂) 2 = 1 := rfl
    rw [e', mul_one, ← hQm] at e
    rw [← e, p1MobInv_p1Mob]
  have hC1 : p1crC1 τ (p1crYs τ a₁ a₂) = nodeSa_c a₁ := by
    rw [p1crC1, hMi, nodeSa_chi_chi_symm]
  have hc0 := nodeSa_c_ne_zero a₁
  have hC2 : p1crC2 τ (p1crYs τ a₁ a₂) = nodeSa_c a₂ := by
    rw [p1crC2, hC1]
    change p1cfC (p1crX τ (p1crYs τ a₁ a₂)) (pt (τ.symm 1)) / _ = _
    rw [hC, hc_def, mul_div_cancel_left₀ _ hc0]
  refine ⟨⟨hG, ?_, ?_, ?_, ?_, ?_, ?_⟩, hC1, hC2⟩
  · rw [hMi]; exact nodeSa_chi_symm_ne _
  · rw [hC1]; exact hc0
  · rw [hC1]; exact (nodeSa_norm_c_lt ha₁.1 ha₁.2).trans (by norm_num)
  · rw [hC1, ← p1tv_lam_eq ha₁.1]; exact hT₁
  · rw [hC2]; exact (nodeSa_norm_c_lt ha₂.1 ha₂.2).trans (by norm_num)
  · rw [hC2, ← p1tv_lam_eq ha₂.1]; exact hT₂

/-- **At `(Θ_C⁻¹ e₀, Θ_C⁻¹ e₁)` the parameters are `(a₁, a₂)`**, for `μₖ` inverting
`a ↦ κ(c(a))` at `aₖ`. -/
theorem p1crAK_Ys {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) (hT₁ : t4γLam a₁ ∈ T₁)
    (hT₂ : t4γLam a₂ ∈ T₂) (hμ₁ : μ₁ (t4γLam a₁) = a₁) (hμ₂ : μ₂ (t4γLam a₂) = a₂) :
    p1crAK τ μ₁ μ₂ (p1crYs τ a₁ a₂) = (a₁, a₂) := by
  obtain ⟨-, h1, h2⟩ := p1crYs_good (τ := τ) ha₁ ha₂ hT₁ hT₂
  rw [p1crAK, h1, h2, ← p1tv_lam_eq ha₁.1, ← p1tv_lam_eq ha₂.1, hμ₁, hμ₂]

end Read

end GWMemoir
