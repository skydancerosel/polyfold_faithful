import SFT.Orbit.OrbitGluing

/-!
# The first coretraction `H : X → V`, and the structure of `X`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.2: (3.10), (3.11), Lemma 3.31, Proposition 3.33,
Theorem 3.36 for the part `X`; blueprint 8.1–8.3.

A loop `γ₀ ∈ [γ]` and decorations `x̂₀`, `ŷ₀` are fixed.  For `(r, (a, w)) ∈ X` let `α = |α| e^{-2πiϑ}` be the coordinate of `a`,
`R = φ(|a|)`, and `q = Ξ(0, T R - φ(r), 0, ϑ)`, the standard map with `c^x = 0`, `m = 0` and the gluing parameter `a`.

* **`corH`**: `H(r, (a, w)) = (r, u)`, `u = q + (β(s - R/2 - 2)(w - q^x), β(-s' - R/2 - 2)((-φ(r)) ∗ w - q^y))`;
  **`corH_fst`**, **`corH_snd`**, `corH_angle`: these are the formulas (3.10), (3.11).
* **Lemma 3.31**: (1) `corH_mem`, `aBar_corH`, `gluePos_corH`: `H(X) ⊆ V`, `r̄ ∘ H = r̄`, `a ∘ H = ā`, `⊕̄ ∘ H = id`;
  `glueBar_surjOn`: `⊕̄` maps `V` onto `Y`; (2) **`isScSmoothMap_corH`**; (3) `isScSmoothOn_corH_gluePos`; (4) is
  `isScSmoothOn_gluePos`.
* **`isImprintedStructure_gluePos`**, `xPolyfold_unique` (Proposition 3.33, Theorem 3.36): the M-polyfold structure of `X` is the one
  given by `⊕̄ : V ∩ {r > 0} → X` and `H`.
* **`isOpenEmbedding_glued`**: for the quotient topology of `⊕̄` on `Y` the set `X` is open and has its original topology.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-! ## 1. The map `H` -/

section Def

variable (o) in
/-- The parameters `(c^x, c^y, m, ϑ) = (0, T φ(|α|) - φ(r), 0, ϑ)`. -/
def corPar (r : ℝ) (α : ℂ) (ϑ : ℝ) : W4 := (0, o.T * glLength α - expProfile r, 0, ϑ)

/-- **The element `u ∈ Z_D` of (3.10), (3.11)**, for the angle `ϑ`. -/
def corU (r : ℝ) (v : (xSc o) 0) (ϑ : ℝ) : ZD D o :=
  zdLift hγ₀ x₀ y₀ (corPar o r v.1 ϑ, v.2 - cutQ hβ hγ₀ (glLength v.1, 0, 0, ϑ))

/-- **The first coretraction** `H(r, (a, w)) = (r, u)`. -/
def corH (z : XD D o hβ) : Ico (0 : ℝ) 1 × ZD D o :=
  (⟨z.1, z.1.2.1.le, z.1.2.2⟩,
    corU hβ hγ₀ x₀ y₀ z.1 (xCut hβ x₀ y₀ z.2) (glTwist (xCut hβ x₀ y₀ z.2).1))

/-- Only the class of `ϑ` in `S¹` matters. -/
lemma corU_congr (r : ℝ) (v : (xSc o) 0) {ϑ ϑ' : ℝ} (h : (ϑ : S1) = ϑ') :
    corU hβ hγ₀ x₀ y₀ r v ϑ = corU hβ hγ₀ x₀ y₀ r v ϑ' := by
  have e : stdLift hγ₀ x₀ y₀ (corPar o r v.1 ϑ) = stdLift hγ₀ x₀ y₀ (corPar o r v.1 ϑ') := by
    simp only [stdLift, corPar, h]
  rw [corU, corU, cutQ_congr hβ hγ₀ rfl h, zdLift, zdLift]
  simp only [e]

lemma xCut_fst (z : XDot D o hβ) : (xCut hβ x₀ y₀ z).1 = GluePar.coord x₀ y₀ (XDot.par hβ z) := rfl

/-- The angle of `H(r, (a, w))` is the angle of `a`. -/
lemma corH_angle (z : XD D o hβ) : (corH hβ hγ₀ x₀ y₀ z).2.1.2.1 =
    ang x₀ ((-(glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1)) +ᵥ y₀) := rfl

/-- `β w = β_{-2} β w`-type rearrangement: `Q + (β w - β Q) = Q + β (w - Q)`. -/
private lemma aux_smul (b : ℝ) (q w v c : Tgt N) (h : c + b • q = b • w) (hv : v = q + c) :
    v = q + b • (w - q) := by
  rw [hv, smul_sub, ← h, add_sub_cancel_right]

/-- **(3.10)**: `ũ^x = q^x + β(s - R/2 - 2)(w - q^x)`, `q^x = (Ts, γ₀(kt))`; `w` has the value `0` outside of `Z_a`, where the
cut-off function is `0`. -/
theorem corH_fst (z : XD D o hβ) (p : HalfP) :
    (corH hβ hγ₀ x₀ y₀ z).2.1.1 (sigmaP x₀ p) = orbQ o γ₀ 0 0 p.1.1 p.2 +
      β (p.1.1 - expProfile (XDot.par hβ z.2).abs / 2 - 2) •
        ((if h : p.1.1 ≤ expProfile (XDot.par hβ z.2).abs then XDot.map hβ z.2
          (twoPt x₀ y₀ p (lowPt (expProfile (XDot.par hβ z.2).abs)
            (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1) p h)) else 0) -
              orbQ o γ₀ 0 0 p.1.1 p.2) := by
  have hR := glLength_coord x₀ y₀ (XDot.par hβ z.2)
  set v := xCut hβ x₀ y₀ z.2
  set c := v.2 - cutQ hβ hγ₀ (glLength v.1, 0, 0, glTwist v.1)
  have h1 : valP c p + valP (cutQ hβ hγ₀ (glLength v.1, 0, 0, glTwist v.1)) p = valP v.2 p := by
    rw [← valP_add, sub_add_cancel]
  rw [valP_cutQ, (xCut_val hβ x₀ y₀ z.2).1] at h1
  refine aux_smul _ _ _ _ (valP c p) ?_ (zdLift_fst hγ₀ x₀ y₀ (corPar o z.1 v.1 (glTwist v.1), c) p)
  change valP c p + β (p.1.1 - glLength v.1 / 2 - 2) • orbQ o γ₀ 0 ((0 : ℝ) : S1) p.1.1 p.2 = _ at h1
  have hR' : glLength v.1 = expProfile (XDot.par hβ z.2).abs := hR
  rw [hR'] at h1
  refine h1.trans ?_
  split_ifs <;> simp

/-- **(3.11)**: `ũ^y = q^y + β(-s' - R/2 - 2)((-φ(r)) ∗ w - q^y)`, `q^y = (Ts' + c^y, γ₀(kt' + kϑ))`, `c^y = T R - φ(r)`; the difference
`(-φ(r)) ∗ w - q^y` is `w - φ(r) ∗ q^y`. -/
theorem corH_snd (z : XD D o hβ) (p : HalfN) :
    (corH hβ hγ₀ x₀ y₀ z).2.1.2.2 (sigmaN y₀ p) =
      tShift (-expProfile z.1) (orbQ o γ₀ 0 0 (p.1.1 + expProfile (XDot.par hβ z.2).abs)
        (p.2 + (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1)) +
      β (-p.1.1 - expProfile (XDot.par hβ z.2).abs / 2 - 2) •
        ((if h : -expProfile (XDot.par hβ z.2).abs ≤ p.1.1 then XDot.map hβ z.2
          (twoPt x₀ y₀ (upPt (expProfile (XDot.par hβ z.2).abs)
            (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1) p h) p) else 0) -
              orbQ o γ₀ 0 0 (p.1.1 + expProfile (XDot.par hβ z.2).abs)
                (p.2 + (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1)))) := by
  have hR := glLength_coord x₀ y₀ (XDot.par hβ z.2)
  set v := xCut hβ x₀ y₀ z.2
  set c := v.2 - cutQ hβ hγ₀ (glLength v.1, 0, 0, glTwist v.1)
  have h1 : valN c p + valN (cutQ hβ hγ₀ (glLength v.1, 0, 0, glTwist v.1)) p = valN v.2 p := by
    rw [← valN_add, sub_add_cancel]
  rw [valN_cutQ, (xCut_val hβ x₀ y₀ z.2).2] at h1
  have hR' : glLength v.1 = expProfile (XDot.par hβ z.2).abs := hR
  change valN c p + β (-p.1.1 - glLength v.1 / 2 - 2) • orbQ o γ₀ 0 ((0 : ℝ) : S1)
    (p.1.1 + glLength v.1) (p.2 + (glTwist v.1 : S1)) = _ at h1
  have h2 := zdLift_snd hγ₀ x₀ y₀ (corPar o z.1 v.1 (glTwist v.1), c) p
  refine h2.trans ?_
  rw [← aux_smul (β (-p.1.1 - expProfile (XDot.par hβ z.2).abs / 2 - 2)) _ _ _ (valN c p) (by
    rw [hR'] at h1
    refine h1.trans ?_
    split_ifs <;> simp) rfl]
  refine Prod.ext ?_ ?_
  · change o.T * p.1.1 + (o.T * glLength v.1 - expProfile z.1) + _ =
      o.T * (p.1.1 + expProfile (XDot.par hβ z.2).abs) + 0 + _ + -expProfile z.1
    rw [hR']; ring
  · change γ₀ (o.k • p.2 + ((0 : ℝ) : S1) + o.k • (glTwist v.1 : S1)) + _ =
      γ₀ (o.k • (p.2 + (glTwist v.1 : S1)) + 0) + _
    rw [smul_add, AddCircle.coe_zero]
    congr 2; abel

end Def

/-! ## 2. Lemma 3.31 (1) -/

section One

/-- **`H(X) ⊆ V ∩ {r > 0}`.** -/
theorem corH_mem (z : XD D o hβ) : corH hβ hγ₀ x₀ y₀ z ∈ vPos D o := by
  refine ⟨?_, z.1.2.1⟩
  refine (mem_vSet_iff_exists (r := ⟨z.1, z.1.2.1.le, z.1.2.2⟩) z.1.2.1 _).2
    ⟨(XDot.par hβ z.2).abs, ⟨lt_of_le_of_ne (gluePar_abs_nonneg _) (XDot.abs_ne hβ z.2).symm,
      gluePar_abs_lt _⟩, ?_⟩
  change _ = expProfile z.1 + zdC (zdLift hγ₀ x₀ y₀ _)
  rw [zdC_zdLift, ← glLength_coord x₀ y₀]
  change _ = expProfile z.1 + (o.T * glLength _ - expProfile z.1 - 0)
  rw [xCut_fst]; ring

/-- The coordinate of `a(H(z))`. -/
lemma parGl_corPar {r : ℝ} (hr : 0 < r) {α : ℂ} (hα : α ≠ 0) :
    parGl o.T (r, corPar o r α (glTwist α)) = α := by
  have h := (eq_orbitRho o.T_pos hr (norm_pos_iff.2 hα) (c := o.T * glLength α - expProfile r - 0) (by
    rw [glLength]; ring)).2
  change orbitGluing o.T r (o.T * glLength α - expProfile r - 0) (glTwist α) = α
  rw [orbitGluing, ← h]
  exact (glTwist_spec α).symm

lemma parQ_corPar (r : ℝ) (α : ℂ) (ϑ : ℝ) :
    parQ o.T (r, corPar o r α ϑ) = (glLength α, 0, 0, ϑ) := by
  have : (expProfile r + (o.T * glLength α - expProfile r - 0)) / o.T = glLength α := by
    have := o.T_pos.ne'
    field_simp; ring
  exact Prod.ext this rfl

/-- **`⊕̄ ∘ H = id_X`.** -/
theorem gluePos_corH (z : XD D o hβ) : gluePos hβ (corH hβ hγ₀ x₀ y₀ z) = z := by
  have h := corH_mem hβ hγ₀ x₀ y₀ z
  refine Prod.ext (Subtype.ext (coe_posPart h.2)) ?_
  refine (gluedPt_zdLift hβ hγ₀ x₀ y₀ h).trans ?_
  change oplus hβ x₀ y₀ (parGl o.T ((z.1 : ℝ), corPar o z.1 _ (glTwist _)),
    cutQ hβ hγ₀ (parQ o.T ((z.1 : ℝ), corPar o z.1 _ (glTwist _))) + ((xCut hβ x₀ y₀ z.2).2 - _)) = z.2
  rw [parGl_corPar z.1.2.1 (xCut_mem hβ x₀ y₀ z.2).1, parQ_corPar, add_sub_cancel]
  exact oplus_xCut hβ x₀ y₀ z.2

/-- **`a ∘ H = ā`.** -/
theorem aBar_corH (z : XD D o hβ) : aBar (corH hβ hγ₀ x₀ y₀ z) = XDot.par hβ z.2 := by
  rw [← par_gluedPt hβ (corH_mem hβ hγ₀ x₀ y₀ z)]
  exact congrArg (fun z : XD D o hβ => XDot.par hβ z.2) (gluePos_corH hβ hγ₀ x₀ y₀ z)

theorem glueBar_corH (z : XD D o hβ) : glueBar hβ (corH hβ hγ₀ x₀ y₀ z) = YD.glued hβ z := by
  rw [glueBar_glued hβ (corH_mem hβ hγ₀ x₀ y₀ z).2, gluePos_corH]

/-- **`⊕̄ : V → Y` is onto.** -/
theorem glueBar_surjective : Surjective fun p : vSet D o => glueBar hβ p.1 := fun y => by
  induction y using YD.ind with
  | h0 u =>
    exact ⟨⟨(⟨0, le_rfl, one_pos⟩, u), zero_mem_vSet rfl u⟩, glueBar_node hβ rfl⟩
  | h1 z =>
    exact ⟨⟨_, (corH_mem hβ o.nonempty_cls.some_mem (Classical.arbitrary _) (Classical.arbitrary _) z).1⟩,
      glueBar_corH hβ _ _ _ z⟩

end One

/-! ## 3. Lemma 3.31 (2), (3) -/

section Two

/-- A smooth branch of the twist near `α₀ ≠ 0`. -/
lemma exists_twist_branch {α₀ : ℂ} (h0 : α₀ ≠ 0) : ∃ (O : Set ℂ) (θ : ℂ → ℝ), IsOpen O ∧ α₀ ∈ O ∧
    (∀ α ∈ O, α ≠ 0) ∧ ContDiffOn ℝ ∞ θ O ∧ ∀ α ∈ O, (θ α : S1) = (glTwist α : S1) := by
  have hs : ∀ α ∈ (fun α : ℂ => α / α₀) ⁻¹' Complex.slitPlane, α ≠ 0 := fun α hα h => by
    have : α / α₀ ≠ 0 := Complex.slitPlane_ne_zero hα
    exact this (by rw [h, zero_div])
  refine ⟨(fun α : ℂ => α / α₀) ⁻¹' Complex.slitPlane, fun α => glTwist (α / α₀) + glTwist α₀,
    Complex.isOpen_slitPlane.preimage (continuous_id.div_const _), ?_, hs, ?_, fun α hα => ?_⟩
  · change α₀ / α₀ ∈ Complex.slitPlane
    rw [div_self h0]; exact Complex.one_mem_slitPlane
  · refine ContDiffOn.add ?_ contDiffOn_const
    have h1 : ContDiffOn ℝ ∞ (fun α : ℂ => Complex.log (α / α₀))
        ((fun α : ℂ => α / α₀) ⁻¹' Complex.slitPlane) := fun α hα =>
      (((Complex.contDiffAt_log hα).restrict_scalars ℝ).comp α
        ((contDiff_id.div_const α₀).contDiffAt)).contDiffWithinAt
    have h2 : ContDiffOn ℝ ∞ (fun α : ℂ => -(Complex.log (α / α₀)).im / (2 * Real.pi))
        ((fun α : ℂ => α / α₀) ⁻¹' Complex.slitPlane) :=
      ((Complex.imCLM.contDiff.comp_contDiffOn h1).neg).div_const _
    exact h2.congr fun α _ => by rw [glTwist, Complex.log_im]
  · have key : ∀ w : ℂ, w = (‖w‖ : ℂ) * cis (-(glTwist w : S1)) := fun w => by
      conv_lhs => rw [glTwist_spec w]
      rw [← AddCircle.coe_neg, cis_coe]
      congr 2; push_cast; ring
    have h1 := key α
    have h2 : α = (‖α‖ : ℂ) * cis (-((glTwist (α / α₀) + glTwist α₀ : ℝ) : S1)) := by
      have h3 : α = (α / α₀) * α₀ := (div_mul_cancel₀ α h0).symm
      have h4 : (‖α‖ : ℂ) = (‖α / α₀‖ : ℂ) * (‖α₀‖ : ℂ) := by
        rw [← Complex.ofReal_mul, ← norm_mul, ← h3]
      rw [AddCircle.coe_add, neg_add, cis_add, h4]
      exact (h3.trans (congrArg₂ (· * ·) (key (α / α₀)) (key α₀))).trans (by ring)
    have hne : (‖α‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hs α hα)
    exact neg_injective (cis_injective (mul_left_cancel₀ hne (h2.symm.trans h1)))

/-- **Lemma 3.31 (2)**: `H : X → V` is sc-smooth, as a map into `[0,1) × Z_D`. -/
theorem isScSmoothMap_corH :
    (xPolyfold D o hβ).IsScSmoothMap (icoPolyfold.prod (zdPolyfold D o)) (corH hβ hγ₀ x₀ y₀) := by
  have hr : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (ScBanach.const ℝ)) (fun z => (z.1 : ℝ)) :=
    IsScSmoothOn.comp isScSmoothMap_ioo_val (isScSmoothMap_fst _ _) (mapsTo_univ _ _)
  have hv : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (xSc o)) (fun z => xCut hβ x₀ y₀ z.2) :=
    IsScSmoothOn.comp (isScSmoothMap_xCut hβ x₀ y₀) (isScSmoothMap_snd _ _) (mapsTo_univ _ _)
  have hα : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (ScBanach.const ℂ))
      (fun z => (xCut hβ x₀ y₀ z.2).1) := IsScSmoothOn.comp isScSmoothMap_sc_fst hv (mapsTo_univ _ _)
  have hh : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (WeightedOrbit.sc o))
      (fun z => (xCut hβ x₀ y₀ z.2).2) := IsScSmoothOn.comp isScSmoothMap_sc_snd hv (mapsTo_univ _ _)
  have hrα : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (ScBanach.const (ℝ × ℂ)))
      (fun z => ((z.1 : ℝ), (xCut hβ x₀ y₀ z.2).1)) :=
    IsScSmoothOn.comp (isScSmoothMap_op (constProdOp ℝ ℂ)) (isScSmoothOn_sc_pair hr hα) (mapsTo_univ _ _)
  refine IsScSmoothOn.prodMk (isScSmoothOn_ico_iff.2 hr) ?_
  refine IsScSmoothOn.of_locally isOpen_univ fun z₀ _ => ?_
  obtain ⟨O, θ, hO, h0, hne, hθ, hθ'⟩ := exists_twist_branch (xCut_mem hβ x₀ y₀ z₀.2).1
  set O' : Set (ℝ × ℂ) := Ioi 0 ×ˢ O
  have hO' : IsOpen O' := isOpen_Ioi.prod hO
  set U : Set (XD D o hβ) := (fun z => ((z.1 : ℝ), (xCut hβ x₀ y₀ z.2).1)) ⁻¹' O'
  have hU : IsOpen U := hO'.preimage (continuousOn_univ.1 hrα.continuousOn)
  have hl : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => glLength q.2) O' := by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖) O' := fun q hq =>
      ((contDiffAt_norm ℝ (hne q.2 hq.2)).comp q contDiffAt_snd).contDiffWithinAt
    exact contDiffOn_expProfile.comp h1 fun q hq => norm_pos_iff.2 (hne q.2 hq.2)
  have he : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => expProfile q.1) O' :=
    contDiffOn_expProfile.comp contDiff_fst.contDiffOn fun q hq => hq.1
  have ht : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => θ q.2) O' :=
    hθ.comp contDiff_snd.contDiffOn fun q hq => hq.2
  have hp : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => corPar o q.1 q.2 (θ q.2)) O' :=
    contDiffOn_const.prodMk (((contDiffOn_const.mul hl).sub he).prodMk (contDiffOn_const.prodMk ht))
  have hc : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => ((glLength q.2, 0, 0, θ q.2) : W4)) O' :=
    hl.prodMk (contDiffOn_const.prodMk (contDiffOn_const.prodMk ht))
  have hrU := hrα.mono hU (subset_univ _)
  have h1 := IsScSmoothOn.comp (isScSmoothOn_const_const hO' hp) hrU fun z hz => hz
  have h2 := IsScSmoothOn.comp (isScSmoothMap_cutQ hβ hγ₀)
    (IsScSmoothOn.comp (isScSmoothOn_const_const hO' hc) hrU fun z hz => hz) (mapsTo_univ _ _)
  have h3 := isScSmoothOn_sc_sub (hh.mono hU (subset_univ _)) h2
  refine ⟨U, hU, ⟨z₀.1.2.1, h0⟩, subset_univ _, (IsScSmoothOn.comp (isScSmoothMap_zdLift hγ₀ x₀ y₀)
    (isScSmoothOn_sc_pair h1 h3) (mapsTo_univ _ _)).congr fun z hz => ?_⟩
  exact corU_congr hβ hγ₀ x₀ y₀ z.1 (xCut hβ x₀ y₀ z.2) (hθ' _ hz.2)

/-- **Lemma 3.31 (3)**: `H ∘ ⊕̄` is sc-smooth on `V ∩ {r > 0}`. -/
theorem isScSmoothOn_corH_gluePos : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn
    (icoPolyfold.prod (zdPolyfold D o)) (corH hβ hγ₀ x₀ y₀ ∘ gluePos hβ) (vPos D o) :=
  IsScSmoothOn.comp (isScSmoothMap_corH hβ hγ₀ x₀ y₀) (isScSmoothOn_gluePos hβ) (mapsTo_univ _ _)

end Two

/-! ## 4. The structure of `X` -/

section Structure

instance vPos_paracompact : ParacompactSpace (vPos D o) := paracompactSpace_of_metrizableSpace _

variable (D o) in
/-- `V ∩ {r > 0}` as an M-polyfold. -/
def vPosPolyfold : MPolyfold (vPos D o) :=
  subPolyfold (isSubMPolyfold_of_isOpen (icoPolyfold.prod (zdPolyfold D o)) (isOpen_vPos (D := D) (o := o)))

/-- **Proposition 3.33, Theorem 3.36 for `X`**: the M-polyfold `X = (0,1) × Ẋ` has the structure given by the imprinting
`⊕̄ : V ∩ {r > 0} → X`, with the global coretraction `H`. -/
theorem isImprintedStructure_gluePos : IsImprintedStructure (vPosPolyfold D o)
    (fun p : vPos D o => gluePos hβ p.1) (xPolyfold D o hβ) where
  isScSmoothMap := IsScSmoothOn.comp (isScSmoothOn_gluePos hβ) (subPolyfold_inclusion_isScSmooth _)
    fun p _ => p.2
  exists_section z := by
    let x₀ : D.X.Dec := Classical.arbitrary _
    let y₀ : D.Y.Dec := Classical.arbitrary _
    have hγ := o.nonempty_cls.some_mem
    exact ⟨univ, fun z => ⟨corH hβ hγ x₀ y₀ z, corH_mem hβ hγ x₀ y₀ z⟩, mem_univ z,
      isScSmoothOn_subPolyfold_of_val _ (isScSmoothMap_corH hβ hγ x₀ y₀),
      fun z _ => gluePos_corH hβ hγ x₀ y₀ z⟩

/-- Every M-polyfold structure on `X` for which `⊕̄` is sc-smooth and has local sc-smooth sections is the given one. -/
theorem xPolyfold_unique {Q : MPolyfold (XD D o hβ)}
    (hQ : IsImprintedStructure (vPosPolyfold D o) (fun p : vPos D o => gluePos hβ p.1) Q) :
    (xPolyfold D o hβ).atlas.Equiv Q.atlas := (isImprintedStructure_gluePos hβ).atlas_equiv hQ

lemma isOpen_range_glued : IsOpen (range (YD.glued (D := D) (o := o) hβ)) := by
  refine (isOpen_yd_iff hβ).2 ?_
  have e : (fun p : vSet D o => glueBar hβ p.1) ⁻¹' range (YD.glued (D := D) (o := o) hβ) =
      {p : vSet D o | 0 < (p.1.1 : ℝ)} := Set.ext fun p => glueBar_mem_range_glued_iff hβ p.1
  rw [e]
  exact isOpen_lt continuous_const
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

/-- **`X` is open in `Y`, and the quotient topology of `⊕̄` induces the original topology on `X`** (Proposition 3.33). -/
theorem isOpenEmbedding_glued : IsOpenEmbedding (YD.glued (D := D) (o := o) hβ) := by
  have hq := (isImprintedStructure_gluePos (D := D) (o := o) hβ).isImprinting.isQuotientMap
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (YD.glued_injective hβ) fun W hW => ?_
  · refine hq.continuous_iff.2 ?_
    have hj : Continuous fun p : vPos D o => (⟨p.1, p.2.1⟩ : vSet D o) :=
      continuous_subtype_val.subtype_mk _
    exact ((continuous_glueBar hβ).comp hj).congr fun p => glueBar_glued hβ p.2.2
  · refine (isOpen_yd_iff hβ).2 ?_
    have hg := (isScSmoothOn_gluePos (D := D) (o := o) hβ).continuousOn
    have h1 := hg.isOpen_inter_preimage isOpen_vPos hW
    have e : (fun p : vSet D o => glueBar hβ p.1) ⁻¹' (YD.glued hβ '' W) =
        Subtype.val ⁻¹' (vPos D o ∩ gluePos hβ ⁻¹' W) := by
      ext p
      constructor
      · rintro ⟨z, hz, h⟩
        have h2 := (glueBar_mem_range_glued_iff hβ p.1).1 ⟨z, h⟩
        refine ⟨⟨p.2, h2⟩, ?_⟩
        have h3 : YD.glued hβ z = glueBar hβ p.1 := h
        rw [glueBar_glued hβ h2] at h3
        change gluePos hβ p.1 ∈ W
        rw [← YD.glued_injective hβ h3]; exact hz
      · rintro ⟨h2, h3⟩
        exact ⟨_, h3, (glueBar_glued hβ h2.2).symm⟩
    rw [e]
    exact h1.preimage continuous_subtype_val

end Structure

end SFT
