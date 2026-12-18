import GWMemoir.P1Mob
import GWMemoir.NodeSaMfdMob
import GWMemoir.NodeDef212Coord
import GWMemoir.P1TripCoord

/-!
# Holomorphic families toward compactness: Möbius maps with prescribed values, and the pair solver

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
solution set of `∂̄_J` is compact), Proposition 3.12 (p. 69) and §2.1 (the glued surfaces `S_a`,
pp. 13, 20), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  The holomorphic objects of the charts have a Möbius main
component `G`, pinned by the values at the stabilization points; the inversion below finds the
gluing parameter and `G` from the values at the marked points, finite-dimensionally.

## The Möbius map with prescribed values at three given points

For distinct `z = (z₀, z₁, z₂)` and `p = (p₀, p₁, p₂)` the map `M_{z,p} = M_p ∘ M_z⁻¹`
(`p1MobOf`) is the only holomorphic automorphism of `S²` with `zᵢ ↦ pᵢ` (`p1MobOf_unique`), and
`(z, p, y) ↦ M_{z,p}(y)` is `C^∞` on `Conf₃ × Conf₃ × S²` (`contMDiff_p1MobOf`,
**`p1_mob_of_three_continuous`**).  `p1cfMob x` is `M_x` for a triple `x ∈ (S²)³`, the identity
off `Conf₃`; it is continuous at every `(x, y)` with `x ∈ Conf₃` (`p1cf_continuousAt_mob`).

## The pair solver

In the coordinate `z = χ` of a main sphere with `e₀, e₁` at `z = 1, i` and a node at `z = 0`, a
ghost carrying two marked points at `w = 1, i` is glued at `z w = c`, so the two points sit at
`z = c, -ic` (`GWMemoir.NodeSaSphere`).  Given the values `P₀, P₁` at `e₀, e₁` and the values
`x, y` at the two ghost points, the pair solver finds `c` and the value `q` of `G` at `e₂` with

  `G = M_{(P₀, P₁, q)}`,   `G(χ⁻¹ c) = x`,   `G(χ⁻¹(-i c)) = y`.

With `M_c` the normalizing Möbius map (`nodeSa_mob`: `e₀ ↦ e₀`, `e₁ ↦ -e₂`, `χ⁻¹ c ↦ e₂`,
`χ⁻¹(-ic) ↦ χ⁻¹ κ(c)`, `e₂ ↦ χ⁻¹ m(c)`) and `Ĝ` the Möbius map with `e₀, -e₂, e₂ ↦ P₀, P₁, x`,
`G = Ĝ ∘ M_c`.  So `κ(c) = χ(Ĝ⁻¹ y)` (`p1cfK`), and `c = κ⁻¹(χ(Ĝ⁻¹ y))` with the explicit
inverse `κ⁻¹(k) = i k/(1 + √(1 - k²))` of `κ(c) = -2ic/(1 - c²)` near `0` (`p1cfKInv`).

* **`p1cf_pair_spec`**: on the open set `p1cfGood ρ` (`x, P₀, P₁` distinct, `y ≠ P₁`,
  `|χ(Ĝ⁻¹ y)| < ρ ≤ 1/4`), `c = p1cfC` and `q = p1cfQ` solve the problem, and `c = 0` iff
  `x = y`;
* **`p1cf_pair_unique`**: every solution `(c', q')` with `|c'| < 1/4` is `(p1cfC, p1cfQ)`;
* **`p1cf_continuousOn_C`**, **`p1cf_continuousOn_Q`**, `p1cf_isOpen_good`: both depend
  continuously on `(P₀, P₁, x, y)`, including at `x = y`, where `c = 0` and `q = x`;
* `p1cf_pair_roundtrip`, `p1cf_good_roundtrip`: the values of `M_Q` at `χ⁻¹ c`, `χ⁻¹(-ic)` give
  back `(c, Q₂)` (nonvacuity of the hypotheses).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Topology

noncomputable section

namespace GWMemoir

/-! ## 1. The Möbius map with prescribed values at three given points -/

/-- **`M_{z,p} = M_p ∘ M_z⁻¹`**, the Möbius map with `zᵢ ↦ pᵢ`. -/
def p1MobOf (z p : p1Conf3) (y : S2) : S2 := p1Mob p (p1MobInv z y)

theorem p1MobOf_eval (z p : p1Conf3) (i : Fin 3) : p1MobOf z p (p1Pt z i) = p1Pt p i := by
  rw [p1MobOf, p1MobInv_eval, p1Mob_eval]

/-- `M_{z,p}` as a holomorphic automorphism. -/
def p1MobOfAut (z p : p1Conf3) : HolAutS2 := p1MAutComp (p1MobAut z).symm (p1MobAut p)

lemma p1MobOfAut_φ (z p : p1Conf3) : (p1MobOfAut z p).φ = p1MobOf z p := rfl

/-- **Uniqueness**: a holomorphic automorphism with `zᵢ ↦ pᵢ` is `M_{z,p}`. -/
theorem p1MobOf_unique (z p : p1Conf3) (Φ : HolAutS2) (h : ∀ i, Φ.φ (p1Pt z i) = p1Pt p i) :
    Φ.φ = p1MobOf z p := by
  have h' : (p1MAutComp (p1MobAut z) Φ).φ = p1Mob p :=
    p1Mob_unique p _ fun i => by
      change Φ.φ (p1Mob z (pt i)) = _
      rw [p1Mob_eval, h]
  funext y
  calc Φ.φ y = Φ.φ (p1Mob z (p1MobInv z y)) := by rw [p1Mob_p1MobInv]
    _ = (p1MAutComp (p1MobAut z) Φ).φ (p1MobInv z y) := rfl
    _ = p1MobOf z p y := by rw [h']; rfl

lemma p1MobOf_inv (z p : p1Conf3) (y : S2) : p1Mob z (p1MobInv p (p1MobOf z p y)) = y := by
  rw [p1MobOf, p1MobInv_p1Mob, p1Mob_p1MobInv]

/-- **`(z, p, y) ↦ M_{z,p}(y)` is `C^∞`** on `Conf₃ × Conf₃ × S²`. -/
theorem contMDiff_p1MobOf :
    ContMDiff (p1I3.prod (p1I3.prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun x : p1Conf3 × p1Conf3 × S2 => p1MobOf x.1 x.2.1 x.2.2) := by
  have h0 : ContMDiff (p1I3.prod (p1I3.prod 𝓘(ℝ, E2))) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun x : p1Conf3 × p1Conf3 × S2 => ((x.1, x.2.2) : p1Conf3 × S2)) :=
    contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
  have hinv : ContMDiff (p1I3.prod (p1I3.prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
        (fun x : p1Conf3 × p1Conf3 × S2 => ((x.1, x.2.2) : p1Conf3 × S2))) :=
    ContMDiff.comp (I' := p1I3.prod 𝓘(ℝ, E2)) contMDiff_p1MobInv h0
  have hpair : ContMDiff (p1I3.prod (p1I3.prod 𝓘(ℝ, E2))) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun x : p1Conf3 × p1Conf3 × S2 => ((x.2.1, p1MobInv x.1 x.2.2) : p1Conf3 × S2)) :=
    (contMDiff_fst.comp contMDiff_snd).prodMk hinv
  have h : ContMDiff (p1I3.prod (p1I3.prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        (fun x : p1Conf3 × p1Conf3 × S2 => ((x.2.1, p1MobInv x.1 x.2.2) : p1Conf3 × S2))) :=
    ContMDiff.comp (I' := p1I3.prod 𝓘(ℝ, E2)) contMDiff_p1Mob hpair
  exact h

/-- **`p1_mob_of_three_continuous`**: the Möbius map with prescribed values `pᵢ` at three distinct
points `zᵢ` depends continuously (indeed smoothly, `contMDiff_p1MobOf`) on `(z, p)`, jointly with
the point of `S²`. -/
theorem p1_mob_of_three_continuous :
    Continuous (fun x : p1Conf3 × p1Conf3 × S2 => p1MobOf x.1 x.2.1 x.2.2) :=
  contMDiff_p1MobOf.continuous

/-- For given points `z`, the map `(p, y) ↦ M_{z,p}(y)` is `C^∞`. -/
theorem contMDiff_p1MobOf_values (z : p1Conf3) :
    ContMDiff (p1I3.prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun x : p1Conf3 × S2 => p1MobOf z x.1 x.2) := by
  have h0 : ContMDiff (p1I3.prod 𝓘(ℝ, E2)) (p1I3.prod (p1I3.prod 𝓘(ℝ, E2))) ∞
      (fun x : p1Conf3 × S2 => ((z, x) : p1Conf3 × p1Conf3 × S2)) :=
    contMDiff_const.prodMk contMDiff_id
  have h : ContMDiff (p1I3.prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      ((fun x : p1Conf3 × p1Conf3 × S2 => p1MobOf x.1 x.2.1 x.2.2) ∘
        (fun x : p1Conf3 × S2 => ((z, x) : p1Conf3 × p1Conf3 × S2))) :=
    ContMDiff.comp (I' := p1I3.prod (p1I3.prod 𝓘(ℝ, E2))) contMDiff_p1MobOf h0
  exact h

/-! ## 2. Möbius maps of triples in `(S²)³` -/

open Classical in
/-- **`M_x` for a triple `x ∈ (S²)³`**: `M_x` if the three points are distinct, the identity
otherwise. -/
def p1cfMob (x : S2 × S2 × S2) (y : S2) : S2 := if h : x ∈ p1Conf3 then p1Mob ⟨x, h⟩ y else y

open Classical in
/-- `M_x⁻¹` for a triple `x ∈ (S²)³`. -/
def p1cfMobInv (x : S2 × S2 × S2) (y : S2) : S2 :=
  if h : x ∈ p1Conf3 then p1MobInv ⟨x, h⟩ y else y

lemma p1cfMob_of {x : S2 × S2 × S2} (h : x ∈ p1Conf3) (y : S2) :
    p1cfMob x y = p1Mob ⟨x, h⟩ y := by
  classical
  unfold p1cfMob; rw [dif_pos h]

lemma p1cfMobInv_of {x : S2 × S2 × S2} (h : x ∈ p1Conf3) (y : S2) :
    p1cfMobInv x y = p1MobInv ⟨x, h⟩ y := by
  classical
  unfold p1cfMobInv; rw [dif_pos h]

lemma p1cf_isOpenEmbedding :
    IsOpenEmbedding (Prod.map ((↑) : p1Conf3 → S2 × S2 × S2) (id : S2 → S2)) :=
  p1Conf3.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id

/-- **`(x, y) ↦ M_x(y)` is continuous at every `x ∈ Conf₃`.** -/
theorem p1cf_continuousAt_mob {x : S2 × S2 × S2} (h : x ∈ p1Conf3) (y : S2) :
    ContinuousAt (fun q : (S2 × S2 × S2) × S2 => p1cfMob q.1 q.2) (x, y) := by
  have he := p1cf_isOpenEmbedding.continuousAt_iff
    (g := fun q : (S2 × S2 × S2) × S2 => p1cfMob q.1 q.2) (x := ((⟨x, h⟩ : p1Conf3), y))
  refine he.1 ?_
  have heq : (fun q : (S2 × S2 × S2) × S2 => p1cfMob q.1 q.2) ∘
      Prod.map ((↑) : p1Conf3 → S2 × S2 × S2) (id : S2 → S2) =
        fun w : p1Conf3 × S2 => p1Mob w.1 w.2 := by
    funext w
    exact p1cfMob_of w.1.2 w.2
  rw [heq]
  exact contMDiff_p1Mob.continuous.continuousAt

/-- **`(x, y) ↦ M_x⁻¹(y)` is continuous at every `x ∈ Conf₃`.** -/
theorem p1cf_continuousAt_mobInv {x : S2 × S2 × S2} (h : x ∈ p1Conf3) (y : S2) :
    ContinuousAt (fun q : (S2 × S2 × S2) × S2 => p1cfMobInv q.1 q.2) (x, y) := by
  have he := p1cf_isOpenEmbedding.continuousAt_iff
    (g := fun q : (S2 × S2 × S2) × S2 => p1cfMobInv q.1 q.2) (x := ((⟨x, h⟩ : p1Conf3), y))
  refine he.1 ?_
  have heq : (fun q : (S2 × S2 × S2) × S2 => p1cfMobInv q.1 q.2) ∘
      Prod.map ((↑) : p1Conf3 → S2 × S2 × S2) (id : S2 → S2) =
        fun w : p1Conf3 × S2 => p1MobInv w.1 w.2 := by
    funext w
    exact p1cfMobInv_of w.1.2 w.2
  rw [heq]
  exact contMDiff_p1MobInv.continuous.continuousAt

/-! ## 3. The normalizing Möbius map `M_c` as a holomorphic automorphism -/

section Mc

variable {c : ℂ}

/-- **`M_c` as a holomorphic automorphism of `S²`**, `c ≠ 1, i` (`nodeSaMfd_mobC`). -/
def p1cfMcAut (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) : HolAutS2 where
  φ := nodeSaMfd_mobC hc1 hcI
  ψ := (nodeSaMfd_mobC hc1 hcI).symm
  smooth_φ := (nodeSaMfd_mobC hc1 hcI).contMDiff
  smooth_ψ := (nodeSaMfd_mobC hc1 hcI).symm.contMDiff
  left y := (nodeSaMfd_mobC hc1 hcI).symm_apply_apply y
  right y := (nodeSaMfd_mobC hc1 hcI).apply_symm_apply y
  holo y v := (congrArg (fun L => L v) (nodeSaMfd_mobC_holo hc1 hcI y)).symm

lemma p1cfMcAut_φ (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) (y : S2) :
    (p1cfMcAut hc1 hcI).φ y = nodeSa_mob c y := nodeSaMfd_mobC_apply hc1 hcI y

lemma p1cf_chi_pt2 : nodeU_chart (pt 2) = 0 :=
  (nodeSa_chi_eq_zero_iff (pt_ne_neg 2)).2 rfl

lemma p1cf_pt2_ne_pt1 : (pt 2 : S2) ≠ pt 1 := fun h => absurd (pt_injective h) (by decide)

lemma p1cf_pt0_ne_pt1 : (pt 0 : S2) ≠ pt 1 := fun h => absurd (pt_injective h) (by decide)

lemma p1cf_pt0_ne_pt2 : (pt 0 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)

/-- `M_c(e₀) = e₀`. -/
lemma p1cf_mob_pt0 (hc1 : c ≠ 1) : nodeSa_mob c (pt 0) = pt 0 := by
  rw [nodeSa_mob_of (pt_ne_neg 0) p1cf_pt0_ne_pt1, nodeU_chart_pt0, nodeSa_M_one hc1,
    nodeSa_chi_symm_one]

/-- `M_c(χ⁻¹ c) = e₂`. -/
lemma p1cf_mob_c (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) :
    nodeSa_mob c (nodeU_chart.symm c) = pt 2 := by
  have hne : nodeU_chart.symm c ≠ pt 1 := by
    intro h; have := congrArg nodeU_chart h
    rw [nodeSa_chi_chi_symm, nodeU_chart_pt1] at this; exact hcI this
  rw [nodeSa_mob_of (nodeSa_chi_symm_ne _) hne, nodeSa_chi_chi_symm, nodeSa_M_self hc1,
    nodeSa_chi_symm_zero]

/-- `M_c(χ⁻¹(-ic)) = χ⁻¹(κ(c))`. -/
lemma p1cf_mob_negIc (hc1 : c ≠ 1) (hcm : c ≠ -1) :
    nodeSa_mob c (nodeU_chart.symm (-Complex.I * c)) = nodeU_chart.symm (nodeSa_kappa c) := by
  have hne : nodeU_chart.symm (-Complex.I * c) ≠ pt 1 := by
    intro h; have := congrArg nodeU_chart h
    rw [nodeSa_chi_chi_symm, nodeU_chart_pt1] at this
    apply hcm
    have h2 : Complex.I * Complex.I * c = -Complex.I * Complex.I := by
      linear_combination (-Complex.I) * this
    linear_combination -h2 + (c + 1) * Complex.I_sq
  rw [nodeSa_mob_of (nodeSa_chi_symm_ne _) hne, nodeSa_chi_chi_symm, nodeSa_M_neg_I_mul hc1 hcm]

/-- `M_c(e₂) = χ⁻¹(m(c))`, `m(c) = -(1 + i)c/(1 - c)`. -/
lemma p1cf_mob_pt2 (hc1 : c ≠ 1) : nodeSa_mob c (pt 2) = nodeU_chart.symm (p1tco_m c) := by
  rw [nodeSa_mob_of (pt_ne_neg 2) p1cf_pt2_ne_pt1, p1cf_chi_pt2, p1tco_M_zero hc1]

lemma p1cf_ne_of_norm {c : ℂ} (hc : ‖c‖ < 1) : c ≠ 1 ∧ c ≠ Complex.I ∧ c ≠ -1 := by
  refine ⟨p1tco_ne_one hc, p1tco_ne_I hc, ?_⟩
  rintro rfl; rw [norm_neg, norm_one] at hc; exact lt_irrefl _ hc

/-- `M_c⁻¹` at the three points. -/
lemma p1cf_mcInv (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) :
    (p1cfMcAut hc1 hcI).ψ (pt 0) = pt 0 ∧ (p1cfMcAut hc1 hcI).ψ (-pt 2) = pt 1 ∧
      (p1cfMcAut hc1 hcI).ψ (pt 2) = nodeU_chart.symm c := by
  have key : ∀ y w : S2, nodeSa_mob c y = w → (p1cfMcAut hc1 hcI).ψ w = y := by
    intro y w h
    rw [← h, ← p1cfMcAut_φ hc1 hcI, (p1cfMcAut hc1 hcI).left]
  exact ⟨key _ _ (p1cf_mob_pt0 hc1), key _ _ nodeSa_mob_pt1, key _ _ (p1cf_mob_c hc1 hcI)⟩

end Mc

/-! ## 4. The inverse of `κ(c) = -2ic/(1 - c²)` near `0` -/

/-- The principal square root `exp(log w / 2)`. -/
def p1cfSq (w : ℂ) : ℂ := Complex.exp (Complex.log w / 2)

lemma p1cfSq_sq {w : ℂ} (hw : w ≠ 0) : p1cfSq w ^ 2 = w := by
  rw [p1cfSq, ← Complex.exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log hw]

lemma p1cfSq_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < (p1cfSq w).re := by
  rw [p1cfSq, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
  have him : (Complex.log w / 2).im = w.arg / 2 := by
    rw [Complex.div_ofNat_im, Complex.log_im]
  rw [him]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  constructor <;> linarith [Real.pi_pos]

lemma p1cf_re_one_sub_sq {κ : ℂ} (hκ : ‖κ‖ < 1) : 0 < (1 - κ ^ 2).re := by
  have h1 : (κ ^ 2).re ≤ ‖κ ^ 2‖ := Complex.re_le_norm _
  rw [norm_pow] at h1
  have h2 : ‖κ‖ ^ 2 < 1 := by nlinarith [norm_nonneg κ]
  rw [Complex.sub_re, Complex.one_re]
  linarith

/-- **`κ⁻¹(k) = i k / (1 + √(1 - k²))`.** -/
def p1cfKInv (κ : ℂ) : ℂ := Complex.I * κ / (1 + p1cfSq (1 - κ ^ 2))

lemma p1cf_one_add_sq_re {κ : ℂ} (hκ : ‖κ‖ < 1) : 1 < (1 + p1cfSq (1 - κ ^ 2)).re := by
  rw [Complex.add_re, Complex.one_re]
  linarith [p1cfSq_re_pos (p1cf_re_one_sub_sq hκ)]

lemma p1cf_one_add_sq_ne {κ : ℂ} (hκ : ‖κ‖ < 1) : 1 + p1cfSq (1 - κ ^ 2) ≠ 0 := by
  intro h; have := p1cf_one_add_sq_re hκ; rw [h, Complex.zero_re] at this; linarith

/-- `|κ⁻¹(k)| ≤ |k|`. -/
lemma p1cf_norm_kInv_le {κ : ℂ} (hκ : ‖κ‖ < 1) : ‖p1cfKInv κ‖ ≤ ‖κ‖ := by
  have h1 : 1 ≤ ‖1 + p1cfSq (1 - κ ^ 2)‖ :=
    (p1cf_one_add_sq_re hκ).le.trans (Complex.re_le_norm _)
  rw [p1cfKInv, norm_div, norm_mul, Complex.norm_I, one_mul]
  exact div_le_self (norm_nonneg _) h1

lemma p1cf_kInv_zero : p1cfKInv 0 = 0 := by simp [p1cfKInv]

lemma p1cf_kInv_eq_zero_iff {κ : ℂ} (hκ : ‖κ‖ < 1) : p1cfKInv κ = 0 ↔ κ = 0 := by
  rw [p1cfKInv, div_eq_zero_iff, mul_eq_zero]
  simp [Complex.I_ne_zero, p1cf_one_add_sq_ne hκ]

/-- **`κ(κ⁻¹(k)) = k`** for `|k| < 1`. -/
theorem p1cf_kappa_kInv {κ : ℂ} (hκ : ‖κ‖ < 1) : nodeSa_kappa (p1cfKInv κ) = κ := by
  set s := p1cfSq (1 - κ ^ 2) with hs_def
  have hw : (1 : ℂ) - κ ^ 2 ≠ 0 := by
    intro h; have := p1cf_re_one_sub_sq hκ; rw [h, Complex.zero_re] at this; linarith
  have hs : s ^ 2 = 1 - κ ^ 2 := p1cfSq_sq hw
  have hd : 1 + s ≠ 0 := p1cf_one_add_sq_ne hκ
  have e1 : 1 - p1cfKInv κ ^ 2 = 2 / (1 + s) := by
    rw [p1cfKInv, ← hs_def]
    field_simp
    linear_combination hs - κ ^ 2 * Complex.I_sq
  unfold nodeSa_kappa
  rw [e1, p1cfKInv, ← hs_def]
  field_simp
  linear_combination (-κ) * Complex.I_sq

/-- `|κ(c)| < 1` for `|c| < 1/4`. -/
lemma p1cf_norm_kappa_lt {c : ℂ} (hc : ‖c‖ < 1 / 4) : ‖nodeSa_kappa c‖ < 1 := by
  have hn := norm_nonneg c
  have h1 : 15 / 16 ≤ ‖1 - c ^ 2‖ := by
    have := norm_sub_norm_le (1 : ℂ) (c ^ 2)
    rw [norm_one, norm_pow] at this
    nlinarith
  unfold nodeSa_kappa
  rw [norm_div, div_lt_one (by linarith), norm_mul, norm_mul, norm_neg, Complex.norm_I,
    Complex.norm_two]
  nlinarith

/-- `|κ(c)| ≤ (32/15)|c|` for `|c| < 1/4`. -/
lemma p1cf_norm_kappa_le {c : ℂ} (hc : ‖c‖ < 1 / 4) : ‖nodeSa_kappa c‖ ≤ 32 / 15 * ‖c‖ := by
  have hn := norm_nonneg c
  have h1 : 15 / 16 ≤ ‖1 - c ^ 2‖ := by
    have := norm_sub_norm_le (1 : ℂ) (c ^ 2)
    rw [norm_one, norm_pow] at this
    nlinarith
  unfold nodeSa_kappa
  rw [norm_div, div_le_iff₀ (by linarith), norm_mul, norm_mul, norm_neg, Complex.norm_I,
    Complex.norm_two]
  nlinarith

/-- **`κ⁻¹(κ(c)) = c`** for `|c| < 1/4`. -/
theorem p1cf_kInv_kappa {c : ℂ} (hc : ‖c‖ < 1 / 4) : p1cfKInv (nodeSa_kappa c) = c := by
  have hk := p1cf_norm_kappa_lt hc
  refine nodeSa_kappa_injOn ((p1cf_norm_kInv_le hk).trans_lt hk) (by linarith) ?_
  rw [p1cf_kappa_kInv hk]

lemma p1cf_continuousAt_kInv {κ : ℂ} (hκ : ‖κ‖ < 1) : ContinuousAt p1cfKInv κ := by
  have hslit : 1 - κ ^ 2 ∈ Complex.slitPlane := Or.inl (p1cf_re_one_sub_sq hκ)
  have h1 : ContinuousAt (fun k : ℂ => p1cfSq (1 - k ^ 2)) κ := by
    have hlog : ContinuousAt (fun k : ℂ => Complex.log (1 - k ^ 2)) κ :=
      ContinuousAt.comp (g := Complex.log) (f := fun k : ℂ => 1 - k ^ 2) (continuousAt_clog hslit)
        (continuous_const.sub (continuous_pow 2)).continuousAt
    exact Complex.continuous_exp.continuousAt.comp (hlog.div_const 2)
  exact (continuous_const.mul continuous_id).continuousAt.div (continuousAt_const.add h1)
    (p1cf_one_add_sq_ne hκ)

/-! ## 5. The pair solver -/

/-- **The points `(e₀, -e₂, e₂)`** of the normalization `Ĝ`. -/
def p1cfZ : p1Conf3 :=
  ⟨(pt 0, -pt 2, pt 2), pt_ne_neg 0, p1cf_pt0_ne_pt2, (pt_ne_neg 2).symm⟩

lemma p1cfZ_pt (i : Fin 3) : p1Pt p1cfZ i = ![pt 0, -pt 2, pt 2] i := by
  fin_cases i <;> rfl

/-- `Ĝ = M_{Z,x}`: the Möbius map with `e₀, -e₂, e₂ ↦ x₀, x₁, x₂`, read as
`M_x ∘ M_Z⁻¹`. -/
def p1cfG (x : S2 × S2 × S2) (w : S2) : S2 := p1cfMob x (p1MobInv p1cfZ w)

/-- `Ĝ⁻¹ y = M_Z(M_x⁻¹ y)`. -/
def p1cfT (x : S2 × S2 × S2) (y : S2) : S2 := p1Mob p1cfZ (p1cfMobInv x y)

/-- **The cross-ratio coordinate** `K = χ(Ĝ⁻¹ y)`, equal to `κ(c)` at a solution. -/
def p1cfK (x : S2 × S2 × S2) (y : S2) : ℂ := nodeU_chart (p1cfT x y)

/-- **The glued coordinate `c`** of the two ghost points, `c = κ⁻¹(K)`. -/
def p1cfC (x : S2 × S2 × S2) (y : S2) : ℂ := p1cfKInv (p1cfK x y)

/-- **The value `q = G(e₂)`** at the node of the main sphere. -/
def p1cfQ (x : S2 × S2 × S2) (y : S2) : S2 :=
  p1cfG x (nodeU_chart.symm (p1tco_m (p1cfC x y)))

/-- **The domain of the pair solver**: `x₀, x₁, x₂` distinct, `y ≠ x₁`, `|K| < ρ`. -/
def p1cfGood (ρ : ℝ) (x : S2 × S2 × S2) (y : S2) : Prop :=
  x ∈ p1Conf3 ∧ y ≠ x.2.1 ∧ ‖p1cfK x y‖ < ρ

section Pair

variable {x : S2 × S2 × S2} {y : S2}

lemma p1cfT_G (hx : x ∈ p1Conf3) (w : S2) : p1cfT x (p1cfG x w) = w := by
  rw [p1cfT, p1cfG, p1cfMob_of hx, p1cfMobInv_of hx, p1MobInv_p1Mob, p1Mob_p1MobInv]

lemma p1cfG_T (hx : x ∈ p1Conf3) (w : S2) : p1cfG x (p1cfT x w) = w := by
  rw [p1cfT, p1cfG, p1cfMob_of hx, p1cfMobInv_of hx, p1MobInv_p1Mob, p1Mob_p1MobInv]

lemma p1cfG_eq (hx : x ∈ p1Conf3) (w : S2) : p1cfG x w = p1MobOf p1cfZ ⟨x, hx⟩ w := by
  rw [p1cfG, p1cfMob_of hx]; rfl

lemma p1cfG_pt0 (hx : x ∈ p1Conf3) : p1cfG x (pt 0) = x.1 := by
  rw [p1cfG_eq hx]; exact p1MobOf_eval p1cfZ ⟨x, hx⟩ 0

lemma p1cfG_neg (hx : x ∈ p1Conf3) : p1cfG x (-pt 2) = x.2.1 := by
  rw [p1cfG_eq hx]; exact p1MobOf_eval p1cfZ ⟨x, hx⟩ 1

lemma p1cfG_pt2 (hx : x ∈ p1Conf3) : p1cfG x (pt 2) = x.2.2 := by
  rw [p1cfG_eq hx]; exact p1MobOf_eval p1cfZ ⟨x, hx⟩ 2

lemma p1cfT_ne_neg (hx : x ∈ p1Conf3) (hy : y ≠ x.2.1) : p1cfT x y ≠ -pt 2 := by
  intro h
  apply hy
  rw [← p1cfG_T hx y, h, p1cfG_neg hx]

lemma p1cfT_eq_pt2_iff (hx : x ∈ p1Conf3) : p1cfT x y = pt 2 ↔ y = x.2.2 := by
  constructor
  · intro h; rw [← p1cfG_T hx y, h, p1cfG_pt2 hx]
  · rintro rfl; rw [← p1cfG_pt2 hx, p1cfT_G hx]

lemma p1cf_good_norm_C {ρ : ℝ} (hρ : ρ ≤ 1 / 4) (h : p1cfGood ρ x y) : ‖p1cfC x y‖ < ρ :=
  (p1cf_norm_kInv_le (by linarith [h.2.2])).trans_lt h.2.2

/-- The automorphism `G = Ĝ ∘ M_c`. -/
def p1cfGA (hx : x ∈ p1Conf3) {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) : HolAutS2 :=
  p1MAutComp (p1cfMcAut hc1 hcI) (p1MobOfAut p1cfZ ⟨x, hx⟩)

lemma p1cfGA_φ (hx : x ∈ p1Conf3) {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) (w : S2) :
    (p1cfGA hx hc1 hcI).φ w = p1cfG x (nodeSa_mob c w) := by
  change p1MobOf p1cfZ ⟨x, hx⟩ ((p1cfMcAut hc1 hcI).φ w) = _
  rw [p1cfMcAut_φ, p1cfG_eq hx]

/-- **The pair solver** (`p1cf_pair_spec`): on `p1cfGood ρ`, `ρ ≤ 1/4`, with `c = p1cfC x y` and
`q = p1cfQ x y`: `|c| < ρ`, `(x₀, x₁, q)` are distinct, `M_{(x₀, x₁, q)}` takes the value `x₂` at
`χ⁻¹ c` and `y` at `χ⁻¹(-ic)`, and `c = 0` exactly when `y = x₂`. -/
theorem p1cf_pair_spec {ρ : ℝ} (hρ : ρ ≤ 1 / 4) (h : p1cfGood ρ x y) :
    ‖p1cfC x y‖ < ρ ∧ (x.1, x.2.1, p1cfQ x y) ∈ p1Conf3 ∧
      p1cfMob (x.1, x.2.1, p1cfQ x y) (nodeU_chart.symm (p1cfC x y)) = x.2.2 ∧
      p1cfMob (x.1, x.2.1, p1cfQ x y) (nodeU_chart.symm (-Complex.I * p1cfC x y)) = y ∧
      (p1cfC x y = 0 ↔ y = x.2.2) := by
  obtain ⟨hx, hy, hK⟩ := h
  have hC := p1cf_good_norm_C hρ ⟨hx, hy, hK⟩
  set c := p1cfC x y with hc_def
  obtain ⟨hc1, hcI, hcm⟩ := p1cf_ne_of_norm (c := c) (by linarith)
  set GA := p1cfGA hx hc1 hcI
  have hφ := p1cfGA_φ hx hc1 hcI
  have h0 : GA.φ (pt 0) = x.1 := by rw [hφ, p1cf_mob_pt0 hc1, p1cfG_pt0 hx]
  have h1 : GA.φ (pt 1) = x.2.1 := by rw [hφ, nodeSa_mob_pt1, p1cfG_neg hx]
  have h2 : GA.φ (pt 2) = p1cfQ x y := by rw [hφ, p1cf_mob_pt2 hc1]; rfl
  have hinj : Injective GA.φ := Function.LeftInverse.injective GA.left
  have hQ : (x.1, x.2.1, p1cfQ x y) ∈ p1Conf3 := by
    refine ⟨fun e => p1cf_pt0_ne_pt1 (hinj (h0.trans (e.trans h1.symm))),
      fun e => p1cf_pt0_ne_pt2 (hinj (h0.trans (e.trans h2.symm))),
      fun e => p1cf_pt2_ne_pt1 (hinj (h2.trans (e.symm.trans h1.symm)))⟩
  have hG : GA.φ = p1Mob ⟨_, hQ⟩ := p1Mob_unique ⟨_, hQ⟩ GA fun i => by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hM : ∀ w, p1cfMob (x.1, x.2.1, p1cfQ x y) w = GA.φ w := fun w => by
    rw [p1cfMob_of hQ, hG]
  have hT := p1cfT_ne_neg hx hy
  refine ⟨hC, hQ, ?_, ?_, ?_⟩
  · rw [hM, hφ, p1cf_mob_c hc1 hcI, p1cfG_pt2 hx]
  · rw [hM, hφ, p1cf_mob_negIc hc1 hcm, hc_def, p1cfC,
      p1cf_kappa_kInv (by linarith : ‖p1cfK x y‖ < 1), p1cfK, nodeSa_chi_symm_chi hT,
      p1cfG_T hx]
  · rw [hc_def, p1cfC, p1cf_kInv_eq_zero_iff (by linarith), p1cfK,
      nodeSa_chi_eq_zero_iff hT, p1cfT_eq_pt2_iff hx]

/-- **Uniqueness for the pair solver** (`p1cf_pair_unique`): on `p1cfGood ρ`, every `c'` with
`|c'| < 1/4` and `q'` with `M_{(x₀, x₁, q')}(χ⁻¹ c') = x₂`, `M_{(x₀, x₁, q')}(χ⁻¹(-ic')) = y` is
`c' = p1cfC x y`, `q' = p1cfQ x y`. -/
theorem p1cf_pair_unique {ρ : ℝ} (h : p1cfGood ρ x y) {c' : ℂ} (hc' : ‖c'‖ < 1 / 4) {q' : S2}
    (hQ' : (x.1, x.2.1, q') ∈ p1Conf3)
    (h1 : p1cfMob (x.1, x.2.1, q') (nodeU_chart.symm c') = x.2.2)
    (h2 : p1cfMob (x.1, x.2.1, q') (nodeU_chart.symm (-Complex.I * c')) = y) :
    c' = p1cfC x y ∧ q' = p1cfQ x y := by
  have hx := h.1
  obtain ⟨hc1, hcI, hcm⟩ := p1cf_ne_of_norm (c := c') (by linarith)
  set H := p1MAutComp (p1cfMcAut hc1 hcI).symm (p1MobAut ⟨_, hQ'⟩)
  have hHφ : ∀ w, H.φ w = p1Mob ⟨_, hQ'⟩ ((p1cfMcAut hc1 hcI).ψ w) := fun _ => rfl
  obtain ⟨i0, i1, i2⟩ := p1cf_mcInv hc1 hcI
  have hH : H.φ = p1MobOf p1cfZ ⟨x, hx⟩ := p1MobOf_unique p1cfZ ⟨x, hx⟩ H fun i => by
    fin_cases i
    · change H.φ (pt 0) = x.1
      rw [hHφ, i0]; exact p1Mob_eval ⟨_, hQ'⟩ 0
    · change H.φ (-pt 2) = x.2.1
      rw [hHφ, i1]; exact p1Mob_eval ⟨_, hQ'⟩ 1
    · change H.φ (pt 2) = x.2.2
      rw [hHφ, i2, ← h1, p1cfMob_of hQ']
  have hval : ∀ w, p1Mob ⟨_, hQ'⟩ w = p1cfG x (nodeSa_mob c' w) := fun w => by
    have := congrFun hH (nodeSa_mob c' w)
    rw [hHφ, ← p1cfMcAut_φ hc1 hcI, (p1cfMcAut hc1 hcI).left] at this
    rw [this, p1cfG_eq hx, p1cfMcAut_φ]
  have hy : y = p1cfG x (nodeU_chart.symm (nodeSa_kappa c')) := by
    rw [← h2, p1cfMob_of hQ', hval, p1cf_mob_negIc hc1 hcm]
  have hK : p1cfK x y = nodeSa_kappa c' := by
    rw [p1cfK, hy, p1cfT_G hx, nodeSa_chi_chi_symm]
  have hC : c' = p1cfC x y := by rw [p1cfC, hK, p1cf_kInv_kappa hc']
  refine ⟨hC, ?_⟩
  have := p1Mob_eval ⟨_, hQ'⟩ 2
  change p1Mob ⟨_, hQ'⟩ (pt 2) = q' at this
  rw [← this, hval, p1cf_mob_pt2 hc1, p1cfQ, ← hC]

/-! ### Continuity -/

lemma p1cf_chi_target (z : ℂ) : z ∈ nodeU_chart.target := by
  have := nodeU_chart.map_source (nodeSa_chi_symm_mem z)
  rwa [nodeSa_chi_chi_symm] at this

lemma p1cf_continuous_chiSymm : Continuous (nodeU_chart.symm : ℂ → S2) :=
  continuous_iff_continuousAt.2 fun z => nodeU_chart.continuousAt_symm (p1cf_chi_target z)

lemma p1cf_continuousAt_chi {w : S2} (hw : w ≠ -pt 2) : ContinuousAt nodeU_chart w :=
  nodeU_chart.continuousAt ((nodeSa_mem_chi_source_iff w).2 hw)

/-- The open set where `x ∈ Conf₃` and `y ≠ x₁`. -/
lemma p1cf_isOpen_pre : IsOpen {q : (S2 × S2 × S2) × S2 | q.1 ∈ p1Conf3 ∧ q.2 ≠ q.1.2.1} :=
  (p1Conf3.isOpen.preimage continuous_fst).inter
    (isOpen_ne_fun continuous_snd (continuous_fst.comp (continuous_snd.comp continuous_fst)))

lemma p1cf_continuousAt_K {x : S2 × S2 × S2} {y : S2} (hx : x ∈ p1Conf3) (hy : y ≠ x.2.1) :
    ContinuousAt (fun q : (S2 × S2 × S2) × S2 => p1cfK q.1 q.2) (x, y) := by
  have hT : ContinuousAt (fun q : (S2 × S2 × S2) × S2 => p1cfT q.1 q.2) (x, y) :=
    (contMDiff_p1Mob_left p1cfZ).continuous.continuousAt.comp (p1cf_continuousAt_mobInv hx y)
  exact ContinuousAt.comp (g := nodeU_chart) (f := fun q : (S2 × S2 × S2) × S2 => p1cfT q.1 q.2)
    (p1cf_continuousAt_chi (p1cfT_ne_neg hx hy)) hT

lemma p1cf_continuousOn_K :
    ContinuousOn (fun q : (S2 × S2 × S2) × S2 => p1cfK q.1 q.2)
      {q | q.1 ∈ p1Conf3 ∧ q.2 ≠ q.1.2.1} :=
  fun _ hq => (p1cf_continuousAt_K hq.1 hq.2).continuousWithinAt

/-- **The domain of the pair solver is open.** -/
theorem p1cf_isOpen_good (ρ : ℝ) : IsOpen {q : (S2 × S2 × S2) × S2 | p1cfGood ρ q.1 q.2} := by
  have := p1cf_continuousOn_K.isOpen_inter_preimage p1cf_isOpen_pre
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := ρ))
  convert this using 1
  ext q
  simp [p1cfGood, and_assoc]

lemma p1cf_continuousAt_C {ρ : ℝ} (hρ : ρ ≤ 1 / 4) {x : S2 × S2 × S2} {y : S2}
    (h : p1cfGood ρ x y) :
    ContinuousAt (fun q : (S2 × S2 × S2) × S2 => p1cfC q.1 q.2) (x, y) :=
  ContinuousAt.comp (g := p1cfKInv) (f := fun q : (S2 × S2 × S2) × S2 => p1cfK q.1 q.2)
    (p1cf_continuousAt_kInv (by linarith [h.2.2])) (p1cf_continuousAt_K h.1 h.2.1)

/-- **`c` depends continuously on `(x, y)`** on the domain of the pair solver. -/
theorem p1cf_continuousOn_C {ρ : ℝ} (hρ : ρ ≤ 1 / 4) :
    ContinuousOn (fun q : (S2 × S2 × S2) × S2 => p1cfC q.1 q.2)
      {q | p1cfGood ρ q.1 q.2} :=
  fun _ hq => (p1cf_continuousAt_C hρ hq).continuousWithinAt

/-- **`q` depends continuously on `(x, y)`** on the domain of the pair solver. -/
theorem p1cf_continuousOn_Q {ρ : ℝ} (hρ : ρ ≤ 1 / 4) :
    ContinuousOn (fun q : (S2 × S2 × S2) × S2 => p1cfQ q.1 q.2)
      {q | p1cfGood ρ q.1 q.2} := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  have hC := p1cf_continuousAt_C hρ hq
  have hc1 : (1 : ℂ) - p1cfC q.1 q.2 ≠ 0 :=
    sub_ne_zero.2 (p1tco_ne_one (by linarith [p1cf_good_norm_C hρ hq])).symm
  have hm : ContinuousAt p1tco_m (p1cfC q.1 q.2) := by
    unfold p1tco_m
    exact ((continuous_const.mul continuous_id).continuousAt).div
      (continuous_const.sub continuous_id).continuousAt hc1
  have hw : ContinuousAt (fun q' : (S2 × S2 × S2) × S2 =>
      p1MobInv p1cfZ (nodeU_chart.symm (p1tco_m (p1cfC q'.1 q'.2)))) q :=
    (contMDiff_p1MobInv_left p1cfZ).continuous.continuousAt.comp
      (p1cf_continuous_chiSymm.continuousAt.comp
        (ContinuousAt.comp (g := p1tco_m) (f := fun q' : (S2 × S2 × S2) × S2 => p1cfC q'.1 q'.2)
          hm hC))
  have hpair : ContinuousAt (fun q' : (S2 × S2 × S2) × S2 =>
      ((q'.1, p1MobInv p1cfZ (nodeU_chart.symm (p1tco_m (p1cfC q'.1 q'.2)))) :
        (S2 × S2 × S2) × S2)) q := continuousAt_fst.prodMk hw
  exact ContinuousAt.comp (g := fun q' : (S2 × S2 × S2) × S2 => p1cfMob q'.1 q'.2)
    (f := fun q' : (S2 × S2 × S2) × S2 =>
      ((q'.1, p1MobInv p1cfZ (nodeU_chart.symm (p1tco_m (p1cfC q'.1 q'.2)))) :
        (S2 × S2 × S2) × S2))
    (p1cf_continuousAt_mob hq.1 (p1MobInv p1cfZ (nodeU_chart.symm (p1tco_m (p1cfC q.1 q.2)))))
    hpair

/-! ### The values at a solution give it back -/

/-- **Round trip**: for `Q ∈ Conf₃` and `|c| < 1/4`, the values `x₂ = M_Q(χ⁻¹ c)` and
`y = M_Q(χ⁻¹(-ic))` give `K = κ(c)`; on `p1cfGood ρ` the solver returns `c` and `Q₂`. -/
theorem p1cf_pair_roundtrip (Q : p1Conf3) {c : ℂ} (hc : ‖c‖ < 1 / 4) :
    (Q.1.1, Q.1.2.1, p1Mob Q (nodeU_chart.symm c)) ∈ p1Conf3 ∧
      p1Mob Q (nodeU_chart.symm (-Complex.I * c)) ≠ Q.1.2.1 ∧
      p1cfK (Q.1.1, Q.1.2.1, p1Mob Q (nodeU_chart.symm c))
        (p1Mob Q (nodeU_chart.symm (-Complex.I * c))) = nodeSa_kappa c := by
  obtain ⟨hc1, hcI, hcm⟩ := p1cf_ne_of_norm (c := c) (by linarith)
  have hinj := p1Mob_injective Q
  have e0 : p1Mob Q (pt 0) = Q.1.1 := p1Mob_eval Q 0
  have e1 : p1Mob Q (pt 1) = Q.1.2.1 := p1Mob_eval Q 1
  have hc0 : nodeU_chart.symm c ≠ pt 0 := by
    intro e; have := congrArg nodeU_chart e
    rw [nodeSa_chi_chi_symm, nodeU_chart_pt0] at this; exact hc1 this
  have hcI' : nodeU_chart.symm c ≠ pt 1 := by
    intro e; have := congrArg nodeU_chart e
    rw [nodeSa_chi_chi_symm, nodeU_chart_pt1] at this; exact hcI this
  have hm1 : nodeU_chart.symm (-Complex.I * c) ≠ pt 1 := by
    intro e; have := congrArg nodeU_chart e
    rw [nodeSa_chi_chi_symm, nodeU_chart_pt1] at this
    apply hcm
    have h2 : Complex.I * Complex.I * c = -Complex.I * Complex.I := by
      linear_combination (-Complex.I) * this
    linear_combination -h2 + (c + 1) * Complex.I_sq
  have hx : (Q.1.1, Q.1.2.1, p1Mob Q (nodeU_chart.symm c)) ∈ p1Conf3 :=
    ⟨Q.2.1, fun e => hc0 (hinj (e0.trans e).symm), fun e => hcI' (hinj (e1.trans e).symm)⟩
  refine ⟨hx, fun e => hm1 (hinj (e.trans e1.symm)), ?_⟩
  -- `M_Q ∘ M_c⁻¹` is `Ĝ`
  set x : S2 × S2 × S2 := (Q.1.1, Q.1.2.1, p1Mob Q (nodeU_chart.symm c))
  set H := p1MAutComp (p1cfMcAut hc1 hcI).symm (p1MobAut Q)
  obtain ⟨i0, i1, i2⟩ := p1cf_mcInv hc1 hcI
  have hH : H.φ = p1MobOf p1cfZ ⟨x, hx⟩ := p1MobOf_unique p1cfZ ⟨x, hx⟩ H fun i => by
    fin_cases i
    · change p1Mob Q ((p1cfMcAut hc1 hcI).ψ (pt 0)) = Q.1.1
      rw [i0, e0]
    · change p1Mob Q ((p1cfMcAut hc1 hcI).ψ (-pt 2)) = Q.1.2.1
      rw [i1, e1]
    · change p1Mob Q ((p1cfMcAut hc1 hcI).ψ (pt 2)) = p1Mob Q (nodeU_chart.symm c)
      rw [i2]
  have hval : p1Mob Q (nodeU_chart.symm (-Complex.I * c)) =
      p1cfG x (nodeU_chart.symm (nodeSa_kappa c)) := by
    have := congrFun hH (nodeSa_mob c (nodeU_chart.symm (-Complex.I * c)))
    change p1Mob Q ((p1cfMcAut hc1 hcI).ψ _) = _ at this
    rw [← p1cfMcAut_φ hc1 hcI, (p1cfMcAut hc1 hcI).left] at this
    rw [this, p1cfMcAut_φ, p1cf_mob_negIc hc1 hcm, p1cfG_eq hx]
  rw [hval, p1cfK, p1cfT_G hx, nodeSa_chi_chi_symm]

/-- **Nonvacuity of `p1cfGood`**: for `Q ∈ Conf₃` and `|κ(c)| < ρ`, `|c| < 1/4`, the values of
`M_Q` lie in the domain of the solver, which returns `(c, Q₂)`. -/
theorem p1cf_good_roundtrip (Q : p1Conf3) {c : ℂ} (hc : ‖c‖ < 1 / 4) {ρ : ℝ}
    (hk : ‖nodeSa_kappa c‖ < ρ) :
    p1cfGood ρ (Q.1.1, Q.1.2.1, p1Mob Q (nodeU_chart.symm c))
        (p1Mob Q (nodeU_chart.symm (-Complex.I * c))) ∧
      p1cfC (Q.1.1, Q.1.2.1, p1Mob Q (nodeU_chart.symm c))
        (p1Mob Q (nodeU_chart.symm (-Complex.I * c))) = c ∧
      p1cfQ (Q.1.1, Q.1.2.1, p1Mob Q (nodeU_chart.symm c))
        (p1Mob Q (nodeU_chart.symm (-Complex.I * c))) = Q.1.2.2 := by
  obtain ⟨hx, hy, hK⟩ := p1cf_pair_roundtrip Q hc
  have hg : p1cfGood ρ _ _ := ⟨hx, hy, by rw [hK]; exact hk⟩
  have hQ : ((Q.1.1, Q.1.2.1, p1Mob Q (nodeU_chart.symm c)).1,
      (Q.1.1, Q.1.2.1, p1Mob Q (nodeU_chart.symm c)).2.1, Q.1.2.2) ∈ p1Conf3 := Q.2
  have hmob : ∀ w, p1cfMob (Q.1.1, Q.1.2.1, Q.1.2.2) w = p1Mob Q w := fun w => by
    rw [p1cfMob_of Q.2]
  obtain ⟨h1, h2⟩ := p1cf_pair_unique hg hc hQ (by rw [hmob]) (by rw [hmob])
  exact ⟨hg, h1.symm, h2.symm⟩

end Pair

end GWMemoir
