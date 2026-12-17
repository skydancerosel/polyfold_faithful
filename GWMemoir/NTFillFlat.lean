import GWMemoir.NTFill
import GWMemoir.P1NCDFlat

/-!
# The part of the gluing parameters of a tree chart is flat at `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Proposition 4.23 (1) (p. 118), for the part
`(a, x) ↦ Σⱼ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + Θ⁻ⱼ x)` of the filled section of a tree chart
(`GWMemoir.ntGl`); the generalization of `GWMemoir.P1NCDFlat` §2–3 from one node to the nodes
of a tree.

For `0 < |aⱼ| < r⁽ʲ⁾` the difference `T⁽ʲ⁾_{aⱼ} η − T⁽ʲ⁾_0 η` is `K η + (1 − π̂)(…)`, carried by
the part `s > σ` of the necks once `σ + 2 < R(aⱼ)/2 + s₀` (`GWMemoir.ntIsFar_ntKL`,
`GWMemoir.ntIsFar_ntThL`); `Θ⁺ⱼ` keeps this property.  Since `R(t bⱼ) → ∞` as `t → 0`, every
continuous linear map reading a bounded part of the necks vanishes on the curve
`t ↦ Θ⁺ⱼ (T⁽ʲ⁾_{t bⱼ} − T⁽ʲ⁾_0) eⱼ` near `t = 0`, hence on its derivative at `t = 0`.

## Main results

* `ntFi_isFar_add`, `ntFi_isFar_up`: sums, and `Θ⁺ⱼ`, keep the far support;
* `ntGlJ_isFar`: `Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + Θ⁻ⱼ x)` is carried by the far part of the
  necks;
* **`ntGl_flat`**: `t ↦ ntGl C e (t b, 0)` has the derivative `0` at `t = 0`, for smooth points
  `eⱼ` and every direction `b ∈ ℂ^{T.k}`;
* **`ntFill_scDeriv`**: at `(0, 0)` the derivative of the filled section on `ntDom` is that of
  `ntN` on the ball: `D f̃(0, 0)(a, v) = D ntN(0) v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The far support -/

section Far

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The sum of two tuples carried by the far part of the necks. -/
lemma ntFi_isFar_add {σ : ℝ} {y z : (fibreBlocks A δ h0 hmono) 0} (hy : ntIsFar σ y)
    (hz : ntIsFar σ z) : ntIsFar σ (y + z) := by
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

/-- `0` is carried by the far part of the necks. -/
lemma ntFi_isFar_zero (σ : ℝ) : ntIsFar σ (0 : (fibreBlocks A δ h0 hmono) 0) := by
  refine ⟨rfl, fun jk => ?_⟩
  filter_upwards [val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg δ h0 hmono 0)] with y hy _
  exact hy

end Far

section Up

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **`Θ⁺ⱼ` keeps the far support.** -/
lemma ntFi_isFar_up (j : Fin T.k) {σ : ℝ} {y : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hy : ntIsFar σ y) : ntIsFar σ (ntUB C j 0 y) := by
  rw [ntUB, ntUpFB_zero]
  refine ⟨funext fun o => H_ext_ae ?_, fun jk => ?_⟩
  · obtain ⟨i, d, k⟩ := o
    refine (coeFn_p1ncgMul (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (contDiff_ntCoefUp (ntNChi3_for C j)) (tsupport_ntCoefUp (C := C) (χ := ntNChi3 T j))
      y i d k).trans ?_
    filter_upwards [val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0)] with x hx
    rw [hy.1]
    change _ = H.val (0 : H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) x
    rw [hx]
    simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    change _ * H.val (0 : H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) x = 0
    rw [hx]; simp
  · change Van (Iic σ) (H.val ((ntNeckSelF (ntNeckOf C j) C.δ C.h0 C.hmono 0
      (p1ncgMul C.δ C.h0 C.hmono (contDiff_ntCoefUp (ntNChi3_for C j))
        (tsupport_ntCoefUp (C := C) (χ := ntNChi3 T j)) 0 y)).2 jk))
    rw [ntNeckSelF_snd]
    split_ifs
    · exact hy.2 jk
    · filter_upwards [val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0)]
        with x hx _
      exact hx

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

/-- **The part of the gluing parameter at the node `j` is carried by the far part of the
necks**, for `‖aⱼ‖ < r⁽ʲ⁾` and `σ + 2 < R(aⱼ)/2 + s₀` when `aⱼ ≠ 0`. -/
lemma ntGlJ_isFar (e : Fin T.k → SC 0) (j : Fin T.k) {p : (parDom VV (ntEuSc C)) 0}
    (ha0 : ‖p.1 j‖ < (ntFiMod C j).r) {σ : ℝ}
    (hσ : p.1 j ≠ 0 → ∀ j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j') :
    ntIsFar σ ((ntGlJ C e j p).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) := by
  by_cases ha : p.1 j = 0
  · have e0 : ntGlJ C e j p = 0 := by
      unfold ntGlJ
      rw [ha, sub_self, map_zero]
    rw [e0]
    exact ntFi_isFar_zero σ
  · rw [ntGlJ_of_ne C e j ha ha0]
    refine ntFi_isFar_up C j ?_
    set y := (e j + ntFiDn C j 0 p.2).1
    have hxy := ntNodeX_ne_ntNodeY C.A j
    have hK := ntIsFar_ntKL (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (hβ := isCutoff_stdCutoff) (ϑ := glTwist (p.1 j)) hxy (hσ ha) y
    have hTh := ntIsFar_ntThL (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (hβ := isCutoff_stdCutoff) (ϑ := glTwist (p.1 j)) hxy (hσ ha)
      (linOpNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2)) y +
        (fibreBlocks C.A C.δ C.h0 C.hmono).incl 0
          (ntKL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
            (ntNodeX C.A j) (ntNodeY C.A j) 0 y))
    have e1 : ntFilled jStd T.chartsOnto C.G C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j)
        (p.1 j) y - linOpNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2)) y =
        (fibreBlocks C.A C.δ C.h0 C.hmono).toBase 1
            (ntKL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
              (ntNodeX C.A j) (ntNodeY C.A j) 0 y) +
          ntThL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
            (ntNodeX C.A j) (ntNodeY C.A j) 0
            (linOpNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2)) y +
              (fibreBlocks C.A C.δ C.h0 C.hmono).incl 0
                (ntKL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
                  (ntNodeX C.A j) (ntNodeY C.A j) 0 y)) := by
      rw [ntFilled]
      change _ = (fibreBlocks C.A C.δ C.h0 C.hmono).incl 0 _ + _
      abel
    rw [e1]
    exact ntFi_isFar_add hK hTh

/-- For every `σ`, `‖t b‖ < ntA0 C` and `σ + 2 < R((t b)ⱼ)/2 + s₀` for `t` near `0`. -/
lemma ntFi_eventually_far (b : VV) (σ : ℝ) (j : Fin T.k) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖t • b‖ < ntA0 C ∧
      ((t • b) j ≠ 0 → ∀ j', σ + 2 < glLength ((t • b) j) / 2 + C.A.s0 j') := by
  set ρ : ℝ := 2 * (σ + 2 + ∑ j, |C.A.s0 j|) with hρ
  have hc : Continuous fun t : ℝ => ‖t • b‖ := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ‖t • b‖ < min (ntA0 C) (glSmall ρ) := by
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    simp only [zero_smul, norm_zero]
    exact lt_min (ntA0_pos C) (glSmall_pos ρ)
  filter_upwards [h1] with t ht
  refine ⟨ht.trans_le (min_le_left _ _), fun hne j' => ?_⟩
  have h2 := lt_glLength hne (((norm_le_pi_norm (t • b) j).trans_lt ht).trans_le
    (min_le_right _ _))
  have hj : |C.A.s0 j'| ≤ ∑ j, |C.A.s0 j| :=
    Finset.single_le_sum (f := fun j => |C.A.s0 j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j')
  have h3 := neg_abs_le (C.A.s0 j')
  rw [hρ] at h2
  linarith

/-! ## 2. Flatness at `a = 0` -/

/-- **The part of the gluing parameter at the node `j` is flat at `a = 0`**, along every smooth
point. -/
theorem ntGlJ_flat {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) (j : Fin T.k) (b : VV) :
    HasDerivAt (fun t : ℝ => ntGlJ C e j (t • b, (0 : (ntEuSc C) 0))) 0 0 := by
  have hd := nt_hasDerivAt_fst (ntA0_pos C) (isScSmooth_ntGlJ C he j).isSc1 b
  set d : (ntFib C) 0 := scDeriv (parU VV (ntEuSc C) (ntA0 C)) (ntGlJ C e j)
    (0 : (parDom VV (ntEuSc C)) 1) (b, (0 : (ntEuSc C) 0)) with hddef
  suffices hz : d = 0 by rw [hz] at hd; exact hd
  have key : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ℓ : (ntFib C) 0 →L[ℝ] Y),
      (∀ᶠ t : ℝ in 𝓝 0, ℓ (ntGlJ C e j (t • b, (0 : (ntEuSc C) 0))) = 0) → ℓ d = 0 := by
    intro Y _ _ ℓ hℓ
    have h1 := ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have h2 : HasDerivAt (fun _ : ℝ => (0 : Y)) (ℓ d) 0 :=
      h1.congr_of_eventuallyEq (hℓ.mono fun t ht => ht.symm)
    exact h2.unique (hasDerivAt_const (0 : ℝ) (0 : Y))
  set sub : (ntFib C) 0 →L[ℝ] (fibreBlocks C.A C.δ C.h0 C.hmono) 0 :=
    ((fibreBlocks C.ntAtlas C.δ C.h0 C.hmono).levelSub
      (fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) 0).subtypeL with hsub
  have hfar : ∀ σ : ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      ntIsFar σ ((ntGlJ C e j (t • b, (0 : (ntEuSc C) 0))).1 :
        (fibreBlocks C.A C.δ C.h0 C.hmono) 0) := fun σ => by
    filter_upwards [ntFi_eventually_far C b σ j] with t ht
    exact ntGlJ_isFar C e j (((norm_le_pi_norm (t • b) j).trans_lt ht.1).trans_le (ntA0_le C j))
      ht.2
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun jk => ?_)
  · exact key ((ContinuousLinearMap.fst ℝ _ _).comp sub) ((hfar 0).mono fun t ht => ht.1)
  · refine p1ncd_eq_zero_of_bumps _ fun f hf hc => ?_
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ s, σ < s → f s = 0 := by
      obtain ⟨R, hR⟩ := (hc.isCompact.isBounded).subset_closedBall (0 : ℝ)
      refine ⟨R, fun s hs => ?_⟩
      by_contra hne
      have := hR (subset_tsupport f (mem_support.2 hne))
      rw [mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith [le_abs_self s]
    exact key (((mulHL f (mult_of_hasCompactSupport hf hc (2 + 0))).comp
        (ContinuousLinearMap.proj jk)).comp ((ContinuousLinearMap.snd ℝ _ _).comp sub))
      ((hfar σ).mono fun t ht => eq_zero_of_van_univ
        (van_mulHL (ht.2 jk) (mult_of_hasCompactSupport hf hc (2 + 0))
          fun s _ hs => hσ s (not_le.1 hs)))

/-- **The part of the gluing parameters is flat at `a = 0`**: `t ↦ ntGl C e (t b, 0)` has the
derivative `0` at `t = 0`, for smooth points `eⱼ` and every `b ∈ ℂ^{T.k}`. -/
theorem ntGl_flat {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) (b : VV) :
    HasDerivAt (fun t : ℝ => ntGl C e (t • b, (0 : (ntEuSc C) 0))) 0 0 := by
  have h := HasDerivAt.sum (u := Finset.univ) fun j _ => ntGlJ_flat C he j b
  rw [Finset.sum_const_zero] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    rw [Finset.sum_apply]
    rfl)

/-- `0` of level `1` lies in the domain `ntDom C hcap`. -/
lemma ntDom_zero_mem (hcap : NTNodeDiscs c) (n : ℕ) :
    (0 : (parDom VV (ntEuSc C)) n) ∈ (parDom VV (ntEuSc C)).lvlSet (ntDom C hcap) n := by
  rw [ScBanach.mem_lvlSet, map_zero]
  refine ⟨?_, ?_⟩
  · change ‖(0 : VV)‖ < ntA0 C
    rw [norm_zero]; exact ntA0_pos C
  · change ‖(0 : (ntEuSc C) 0)‖ < ntRad C hcap
    rw [norm_zero]; exact ntRad_pos C hcap

/-- **The derivative of the filled section at `(0, 0)`** on `ntDom` is the derivative of `ntN` at
`0` on the ball: `D f̃(0, 0)(a, v) = D ntN(0) v`. -/
theorem ntFill_scDeriv (hcap : NTNodeDiscs c) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) (p : (parDom VV (ntEuSc C)) 0) :
    scDeriv (ntDom C hcap) (ntFill C hcap e) (0 : (parDom VV (ntEuSc C)) 1) p =
      scDeriv {x : (ntEuSc C) 0 | ‖x‖ < ntRad C hcap} (ntN C hcap) (0 : (ntEuSc C) 1) p.2 :=
  nt_scDeriv_fill (ntA0_pos C) (isOpen_lt continuous_norm continuous_const)
    (show ‖(0 : (ntEuSc C) 0)‖ < ntRad C hcap by rw [norm_zero]; exact ntRad_pos C hcap)
    (isScSmooth_ntN_ball C hcap _).isSc1 (isScSmooth_ntGl C he).isSc1
    (fun x => ntGl_zero C e x) (ntGl_flat C he) (isScSmooth_ntFill_dom C hcap he).isSc1
    (fun _ _ => rfl) (ntDom_zero_mem C hcap 1) p

end Up

end GWMemoir
