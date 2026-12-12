import GWMemoir.P1NCDFill

/-!
# The part of the gluing parameter of a ghost-bubble chart is flat at `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Proposition 4.23 (1) (p. 118), for the part `(a, x) ↦ Θ⁺ (T_a − T_0)(e + Θ⁻ x)` of the filled
section of the chart of a stratum `D_{ij}` (`GWMemoir.p1ncgGlue`).

For `0 < |a| < a₀` the difference `T_a η − T_0 η` is carried by the part `s > σ` of the necks
as soon as `σ + 2 < R(a)/2 + s₀` (`GWMemoir.isFar_glKL`, `GWMemoir.isFar_glTheta`), and
`R(a) → ∞` as `a → 0`.  So every continuous linear map which only reads a bounded part of the
necks vanishes on `Θ⁺ (T_a − T_0) η` for small `a`, and hence on the derivative at `t = 0` of
`t ↦ Θ⁺ (T_{tb} − T_0) e`, which exists for a smooth point `e`.

* `p1ncd_eq_zero_of_bumps`: an element of `H^{m,δ}` killed by the multiplication with every
  smooth function of compact support in `s` is `0`;
* `P1NCDFar`, `p1ncd_glue_isFar`: `Θ⁺ (T_a − T_0) η` has no disc blocks and neck blocks vanishing on
  `s ≤ σ`, when `σ + 2 < R(a)/2 + s₀`;
* **`p1ncdFlat_of_smooth`**: `P1NCDFlat e` for every smooth point `e`;
* **`p1ncd_derivOpAt_smooth`**: `D f̃(0, 0)(a, v) = p1ncdD v` for every smooth point `e`;
* **`p1ncd_hasDerivAt_F0`**: for a direction `k` of level `1`, the blocks `t ↦ p1ncF0 (t k)` of
  the section over `a = 0` have the derivative `p1ncdD k` at `t = 0`;
* **`p1ncdFactor_iff`**: `P1NCDFactor N` holds exactly when these derivatives are `p1nclD N k`;
* **`p1ncd_kerHol_smooth`**, `p1ncd_ker_iff_smooth`: the kernel statements of
  `GWMemoir.P1NCDFill` for every smooth point `e`, under `P1NCDFactor`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Elements of `H^{m,δ}` killed by the multipliers of compact support -/

/-- **An element of `H^{m,δ}` killed by the multiplication with every smooth function of
compact support in `s` is `0`.** -/
lemma p1ncd_eq_zero_of_bumps {m : ℕ} {d : ℝ} {hd : 0 ≤ d} (u : H m hd)
    (h : ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f),
      mulHL f (mult_of_hasCompactSupport hf hc m) u = 0) : u = 0 := by
  refine eq_zero_of_van_univ ?_
  have hb : ∀ n : ℤ, ∀ᵐ x ∂cyl, |x.1 - (n : ℝ)| < 1 → valCLM m hd u x = 0 := fun n => by
    set f : ContDiffBump ((n : ℝ)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩ with hfdef
    have h1 := val_mulHL (m := m) (hδ := hd) f
      (mult_of_hasCompactSupport f.contDiff f.hasCompactSupport m) u
    rw [h f f.contDiff f.hasCompactSupport, map_zero] at h1
    filter_upwards [h1, Lp.coeFn_zero ℝ 2 cyl] with x e1 e2 hx
    rw [e2] at e1
    have hpos : 0 < f x.1 := f.pos_of_mem_ball (by
      rw [mem_ball, Real.dist_eq]; exact hx)
    have e3 : f x.1 * valCLM m hd u x = 0 := e1.symm
    rcases mul_eq_zero.1 e3 with h0 | h0
    · exact absurd h0 hpos.ne'
    · exact h0
  filter_upwards [ae_all_iff.2 hb] with x hx _
  refine hx (round x.1) ?_
  exact lt_of_le_of_lt (abs_sub_round x.1) (by norm_num)

/-! ## 2. The difference `T_a − T_0` is carried by the far part of the necks -/

section Far

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The sum of two tuples carried by the far part of the necks. -/
lemma p1ncd_isFar_add {σ : ℝ} {y z : (fibreBlocks A δ h0 hmono) 0} (hy : IsFar σ y)
    (hz : IsFar σ z) : IsFar σ (y + z) := by
  refine ⟨?_, fun jk => ?_⟩
  · change y.1 + z.1 = 0
    rw [hy.1, hz.1, add_zero]
  · have e : H.val ((y + z).2 jk) = valCLM _ _ (y.2 jk) + valCLM _ _ (z.2 jk) :=
      map_add (valCLM _ _) (y.2 jk) (z.2 jk)
    rw [e]
    filter_upwards [hy.2 jk, hz.2 jk, Lp.coeFn_add (valCLM _ _ (y.2 jk)) (valCLM _ _ (z.2 jk))]
      with x h1 h2 h3 hx
    rw [h3, Pi.add_apply]
    have e1 : valCLM _ _ (y.2 jk) x = 0 := h1 hx
    have e2 : valCLM _ _ (z.2 jk) x = 0 := h2 hx
    rw [e1, e2, add_zero]

end Far

section Glue

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (G : GlueDataN A) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SE" => secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono

/-- **`T_a η − T_0 η` is carried by the far part of the necks**, for `0 < |a| < a₀` and
`σ + 2 < R(a)/2 + s₀`. -/
lemma p1ncd_filled_isFar {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) {σ : ℝ}
    (hσ : ∀ j, σ + 2 < glLength a / 2 + A.s0 j) (η : SE 0) :
    IsFar σ (filledOp jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ha ha0 0 η -
      DD 0 η).1 := by
  have e : (filledOp jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ha ha0 0 η -
      DD 0 η).1 =
      (fibreBlocks A δ h0 hmono).toBase 1 (glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
          (glTwist a) (glNodeX A) (glNodeY A) 0 η.1) +
        glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
          (glNodeY A) 0 ((DD 0 η).1 +
            (fibreBlocks A δ h0 hmono).incl 0 (glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
              (glTwist a) (glNodeX A) (glNodeY A) 0 η.1)) := by
    change (filledOp jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ha ha0 0 η).1 -
      (DD 0 η).1 = _
    rw [filledOp_val, one_smul]
    change _ = (fibreBlocks A δ h0 hmono).incl 0 _ + _
    abel
  rw [e]
  exact p1ncd_isFar_add δ h0 hmono (isFar_glKL (glNodeX_ne_glNodeY A) hσ _)
    (isFar_glTheta (glNodeX_ne_glNodeY A) hσ _)

/-- A tuple of fibre blocks at `u₀` with no disc blocks and neck blocks vanishing on `s ≤ σ`. -/
def P1NCDFar (σ : ℝ) (y : (FB) 0) : Prop :=
  y.1 = 0 ∧ ∀ jk, Van (Iic σ) (H.val (y.2 jk))

/-- **`Θ⁺ (T_a − T_0)(e + Θ⁻ x)` has no disc blocks, and its neck blocks vanish on `s ≤ σ`**,
for `|a| < a₀` and `σ + 2 < R(a)/2 + s₀` when `a ≠ 0`. -/
lemma p1ncd_glue_isFar (e : SE 0) {a : ℂ} (ha0 : ‖a‖ < glA0 hG) {σ : ℝ}
    (hσ : a ≠ 0 → ∀ j, σ + 2 < glLength a / 2 + A.s0 j) (x : EU 0) :
    P1NCDFar hA δ h0 hmono σ (p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e (a, x)).1 := by
  by_cases ha : a = 0
  · subst ha
    rw [p1ncgGlue_zero]
    refine ⟨rfl, fun jk => ?_⟩
    filter_upwards [val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg δ h0 hmono 0)] with y hy _
    exact hy
  · rw [p1ncgGlue_of_ne hA δ h0 hmono hD G hG hδ hδ0 e ha ha0, p1ncgUpF_coe]
    have hf := p1ncd_filled_isFar hA δ h0 hmono G hG hδ hδ0 ha ha0 (hσ ha)
      (e + p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 0 x)
    set z := (filledOp jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ha ha0 0
      (e + p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 0 x) -
        DD 0 (e + p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 0 x)).1 with hz
    refine ⟨funext fun o => H_ext_ae ?_, fun jk => hf.2 jk⟩
    obtain ⟨i, d, k⟩ := o
    refine (coeFn_p1ncgMul (δ := δ) (h0 := h0) (hmono := hmono)
      (contDiff_p1ndCoefUp (p1ncgChi_cut hA) (p1ncgChi_smooth hA))
      (tsupport_p1ndCoefUp (A := A) (χ := p1ncgChi hA)) z i d k).trans ?_
    filter_upwards [val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg δ h0 hmono 0)] with y hy
    rw [hf.1]
    change _ = H.val (0 : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) y
    rw [hy]
    simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    change _ * H.val (0 : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) y = 0
    rw [hy]; simp

/-- For every `σ`, `σ + 2 < R(t b)/2 + s₀` and `|t b| < a₀` for `t` near `0`. -/
lemma p1ncd_eventually_far (b : ℂ) (σ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ) * b‖ < glA0 hG ∧
      ((t : ℂ) * b ≠ 0 → ∀ j, σ + 2 < glLength ((t : ℂ) * b) / 2 + A.s0 j) := by
  set ρ : ℝ := 2 * (σ + 2 + ∑ j, |A.s0 j|) with hρ
  have hc : Continuous fun t : ℝ => ‖(t : ℂ) * b‖ := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ) * b‖ < min (glA0 hG) (glSmall ρ) := by
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    simp only [Complex.ofReal_zero, zero_mul, norm_zero]
    exact lt_min (glA0_pos hG) (glSmall_pos ρ)
  filter_upwards [h1] with t ht
  refine ⟨ht.trans_le (min_le_left _ _), fun hne j => ?_⟩
  have h2 := lt_glLength hne (ht.trans_le (min_le_right _ _))
  have hj : |A.s0 j| ≤ ∑ j, |A.s0 j| :=
    Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h3 := neg_abs_le (A.s0 j)
  rw [hρ] at h2
  linarith

/-! ## 3. Flatness at `a = 0` -/

/-- **The part of the gluing parameter is flat at `a = 0` along every smooth point `e`.** -/
theorem p1ncdFlat_of_smooth {e : SE 0} (he : e ∈ (SE).smooth) :
    P1NCDFlat hA δ h0 hmono hD G hG hδ hδ0 e := by
  intro b
  have hd := p1ncd_hasDerivAt_fst (glA0_pos hG)
    (isScSmooth_p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 he).isSc1 b
  set d : (FU) 0 := scDeriv (linFamU EU (glA0 hG)) (p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e)
    (0 : (linFamDom EU) 1) (b, (0 : EU 0)) with hddef
  suffices hz : d = 0 by rw [hz] at hd; exact hd
  -- a continuous linear map vanishing on the curve near `t = 0` vanishes on `d`
  have key : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (ℓ : (FU) 0 →L[ℝ] X),
      (∀ᶠ t : ℝ in 𝓝 0,
        ℓ (p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e ((t : ℂ) * b, (0 : EU 0))) = 0) →
      ℓ d = 0 := by
    intro X _ _ ℓ hℓ
    have h1 := ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have h2 : HasDerivAt (fun _ : ℝ => (0 : X)) (ℓ d) 0 :=
      h1.congr_of_eventuallyEq (hℓ.mono fun t ht => ht.symm)
    exact h2.unique (hasDerivAt_const (0 : ℝ) (0 : X))
  set sub : (FU) 0 →L[ℝ] (FB) 0 :=
    ((fibreBlocks (p1NAtlas A hA) δ h0 hmono).levelSub
      (fibreSpace jStd (p1NAtlas A hA) δ h0 hmono) 0).subtypeL with hsub
  have hfar : ∀ σ : ℝ, ∀ᶠ t : ℝ in 𝓝 0, P1NCDFar hA δ h0 hmono σ
      (p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e ((t : ℂ) * b, (0 : EU 0))).1 := fun σ => by
    filter_upwards [p1ncd_eventually_far hG b σ] with t ht
    exact p1ncd_glue_isFar hA δ h0 hmono hD G hG hδ hδ0 e ht.1 ht.2 0
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun jk => ?_)
  · -- the disc blocks
    have h1 := key ((ContinuousLinearMap.fst ℝ _ _).comp sub)
      ((hfar 0).mono fun t ht => ht.1)
    exact h1
  · -- the neck blocks
    refine p1ncd_eq_zero_of_bumps _ fun f hf hc => ?_
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ s, σ < s → f s = 0 := by
      obtain ⟨R, hR⟩ := (hc.isCompact.isBounded).subset_closedBall (0 : ℝ)
      refine ⟨R, fun s hs => ?_⟩
      by_contra hne
      have := hR (subset_tsupport f (mem_support.2 hne))
      rw [mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith [le_abs_self s]
    have h1 := key (((mulHL f (mult_of_hasCompactSupport hf hc (2 + 0))).comp
        (ContinuousLinearMap.proj jk)).comp ((ContinuousLinearMap.snd ℝ _ _).comp sub))
      ((hfar σ).mono fun t ht => eq_zero_of_van_univ
        (van_mulHL (ht.2 jk) (mult_of_hasCompactSupport hf hc (2 + 0))
          fun s _ hs => hσ s (not_le.1 hs)))
    exact h1

/-! ## 4. The remaining statement as a directional derivative -/

/-- **The blocks of the section over `a = 0` have the directional derivative `p1ncdD` at `0`**
along the directions of level `1`: `t ↦ p1ncF0 (t k)` has the derivative `p1ncdD k` in the
fibre blocks at `t = 0`. -/
theorem p1ncd_hasDerivAt_F0 (k : (EU) 1) :
    HasDerivAt (fun t : ℝ => p1ncF0 hA δ h0 hmono hD (t • (EU).toBase 1 k))
      (p1ncdD hA δ h0 hmono hD G hG hδ hδ0 hs0 0 ((EU).toBase 1 k)).1 0 := by
  have hF := p1ncd_hasFDerivAt (p1ncs_isOpen_ball hA δ h0 hmono hD _)
    (isScSmooth_p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0
      (p1ncb_discPart hA δ h0 hmono hD hG hδ hδ0 hs0)).isSc1
    (p1ncd_zero_mem_lvlSet (p1ncd_zero_mem_ball hA δ h0 hmono hD hs0))
  rw [p1ncd_scDeriv_g] at hF
  have h1 := hasDerivAt_line hF k
  set sub : (FU) 0 →L[ℝ] (FB) 0 :=
    ((fibreBlocks (p1NAtlas A hA) δ h0 hmono).levelSub
      (fibreSpace jStd (p1NAtlas A hA) δ h0 hmono) 0).subtypeL with hsub
  have h2 := sub.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  refine h2.congr_of_eventuallyEq ?_
  have hc : Continuous fun t : ℝ => ‖t • (EU).toBase 1 k‖ := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ‖t • (EU).toBase 1 k‖ < p1ncbRad hA δ h0 hmono hD hs0 := by
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    simp only [zero_smul, norm_zero]
    exact p1ncbRad_pos hA δ h0 hmono hD hs0
  filter_upwards [hev] with t ht
  have e := p1ncsG_coe hA δ h0 hmono hD G hG hδ hδ0 hs0
    (p1ncb_discPart hA δ h0 hmono hD hG hδ hδ0 hs0) _ ht
  rw [← e]
  change _ = (p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0)
    ((EU).toBase 1 (0 + t • k))).1
  rw [zero_add, map_smul]

/-- **`P1NCDFactor` as a directional derivative**: the operator `p1nclD` along `u₀` is `p1ncdD`
in the fibre blocks exactly when, for every direction `k` of level `1`, the blocks
`t ↦ p1ncF0 (t k)` of the representatives of `f_{u₀}(t η_k)` have the derivative `p1nclD k` at
`t = 0`. -/
theorem p1ncdFactor_iff (N : P1NCLData A) :
    P1NCDFactor hA δ h0 hmono hD G hG hδ hδ0 hs0 N ↔
      ∀ k : (EU) 1, HasDerivAt (fun t : ℝ => p1ncF0 hA δ h0 hmono hD (t • (EU).toBase 1 k))
        (p1nclD N hA δ h0 hmono hD 0 ((EU).toBase 1 k)) 0 := by
  constructor
  · intro hN k
    rw [hN]
    exact p1ncd_hasDerivAt_F0 hA δ h0 hmono hD G hG hδ hδ0 hs0 k
  · intro h v
    set sub : (FU) 0 →L[ℝ] (FB) 0 :=
      ((fibreBlocks (p1NAtlas A hA) δ h0 hmono).levelSub
        (fibreSpace jStd (p1NAtlas A hA) δ h0 hmono) 0).subtypeL with hsub
    have hk : ∀ k : (EU) 1, p1nclD N hA δ h0 hmono hD 0 ((EU).toBase 1 k) =
        sub (p1ncdD hA δ h0 hmono hD G hG hδ hδ0 hs0 0 ((EU).toBase 1 k)) := fun k =>
      (h k).unique (p1ncd_hasDerivAt_F0 hA δ h0 hmono hD G hG hδ hδ0 hs0 k)
    have hd : DenseRange ((EU).toBase 1) := (EU).denseRange_inclK 0 1
    have := hd.equalizer (g := fun w => p1nclD N hA δ h0 hmono hD 0 w)
      (h := fun w => sub (p1ncdD hA δ h0 hmono hD G hG hδ hδ0 hs0 0 w))
      (p1nclD N hA δ h0 hmono hD 0).continuous
      (sub.continuous.comp (p1ncdD hA δ h0 hmono hD G hG hδ hδ0 hs0 0).continuous) (funext hk)
    exact congrFun this v

variable {hA δ h0 hmono hD G hG hδ hδ0 hs0}

/-- **The linearization of the filled section at the centre `(0, 0)`**, for a smooth point
`e`: `D f̃(0, 0)(a, v) = p1ncdD v`. -/
theorem p1ncd_derivOpAt_smooth {e : SE 0} (he : e ∈ (SE).smooth)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet
      (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0}) 1)
    (p : (linFamDom EU) 0) :
    derivOpAt (isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 he) hx0
        (linFamDom EU).zero_mem_smoothLvl_one 0 p =
      p1ncdD hA δ h0 hmono hD G hG hδ hδ0 hs0 0 p.2 :=
  p1ncd_derivOpAt hA δ h0 hmono hD G hG hδ hδ0 hs0 he
    (p1ncdFlat_of_smooth hA δ h0 hmono hD G hG hδ hδ0 he) hx0 p

/-- **The kernel of the linearization of the filled section at the centre**, for a smooth
point `e`: under `P1NCDFactor`, `D f̃(0, 0)(a, v) = 0` exactly when `η_v` is a holomorphic field
along `u₀`. -/
theorem p1ncd_ker_iff_smooth {N : P1NCLData A}
    (hN : P1NCDFactor hA δ h0 hmono hD G hG hδ hδ0 hs0 N) {e : SE 0} (he : e ∈ (SE).smooth)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet
      (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0}) 1)
    (p : (linFamDom EU) 0) :
    derivOpAt (isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 he) hx0
        (linFamDom EU).zero_mem_smoothLvl_one 0 p = 0 ↔
      P1NCHol (p1NEta hA δ h0 hmono hD p.2) :=
  p1ncd_ker_iff hA δ h0 hmono hD G hG hδ hδ0 hs0 hN he
    (p1ncdFlat_of_smooth hA δ h0 hmono hD G hG hδ hδ0 he) hx0 p

/-- **`P1NCKerHol` for the linearization of the filled section at the centre**, for a smooth
point `e`, under `P1NCDFactor`. -/
theorem p1ncd_kerHol_smooth {N : P1NCLData A}
    (hN : P1NCDFactor hA δ h0 hmono hD G hG hδ hδ0 hs0 N) {e : SE 0} (he : e ∈ (SE).smooth)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet
      (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0}) 1) :
    P1NCKerHol hA δ h0 hmono hD
      (derivOpAt (isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 he) hx0
        (linFamDom EU).zero_mem_smoothLvl_one) :=
  p1ncd_kerHol hA δ h0 hmono hD G hG hδ hδ0 hs0 hN he
    (p1ncdFlat_of_smooth hA δ h0 hmono hD G hG hδ hδ0 he) hx0

end Glue

end GWMemoir
